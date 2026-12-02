import ECDLog.EC.AddSystem

/-!
# Encoding elliptic-curve point addition

Point addition for Corollary 2 (Elliptic curves) of the paper, stated against Mathlib's group law on
`W.toAffine.Point` for an elliptic curve `W` in short Weierstrass form over `ZMod p`.

A point is represented by an identity bit `ι` and two `b`-bit canonical coordinates: `ι = 1`
and `x = y = 0` for the identity, otherwise `ι = 0` and the affine coordinates.

## Main definitions

* `ECDLog.EC.PtIdx b`: the interface positions of one point.
* `ECDLog.EC.pointBits`: the representation of a point.
* `ECDLog.EC.addLang`: the relation `P₁ + P₂ = P₃`.
* `ECDLog.EC.sumLang`: the relation `A₁ + ⋯ + A_m = R`.
* `ECDLog.EC.coords`: the coordinates `(ι, x, y)` of a point in `ZMod p`.

## Main results

* `ECDLog.EC.pointBits_injective`: the representation is injective when `p ≤ 2^b`.
* `ECDLog.EC.muxv_eq`: the multiplexer of `ECDLog.EC.addCs` computes the group law.
* `ECDLog.EC.lang_addGadgets`: the point-addition gadgets encode `addLang`.
* `ECDLog.EC.addLang_hasParsimoniousEncoding`, `ECDLog.EC.sumLang_hasParsimoniousEncoding`
  (the circuit `C_+` in the proof of Corollary 2).
-/

namespace ECDLog

namespace EC

/-- Interface positions of one point with `b`-bit coordinates: the identity bit, then the bits
of `x`, then the bits of `y`. -/
abbrev PtIdx (b : ℕ) : Type :=
  Unit ⊕ Fin b ⊕ Fin b

/-- The points of the curve `W`, with Mathlib's group law: the group `E(𝔽_p)` of the paper, also
written `E` in the documentation here. -/
abbrev Points {p : ℕ} (W : WeierstrassCurve (ZMod p)) : Type :=
  W.toAffine.Point

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))

/-- The bit representation of a point with `b`-bit coordinates. -/
def pointBits (b : ℕ) : Points W → PtIdx b → Bool
  | .zero => Sum.elim (fun _ ↦ true) fun _ ↦ false
  | .some x y _ => Sum.elim (fun _ ↦ false) (Sum.elim (toBits b x.val) (toBits b y.val))

/-- The bits of a tuple of points. -/
def pointsBits {k : ℕ} (b : ℕ) (A : Fin k → Points W) : Fin k × PtIdx b → Bool :=
  fun t ↦ pointBits W b (A t.1) t.2

/-- The relation `P₁ + P₂ = P₃` on the bit representations of points. -/
def addLang (b : ℕ) : Set (Fin 3 × PtIdx b → Bool) :=
  {w | ∃ P₁ P₂ : Points W, w = pointsBits W b ![P₁, P₂, P₁ + P₂]}

/-- The relation `A₁ + ⋯ + A_m = R` on the bit representations of points; the last of the
`m + 1` interface points is `R`. -/
def sumLang (b m : ℕ) : Set (Fin (m + 1) × PtIdx b → Bool) :=
  {w | ∃ A : Fin m → Points W, w = pointsBits W b (Fin.snoc A (∑ i, A i))}

/-- `pointBits` is injective as soon as the coordinates fit into `b` bits. -/
theorem pointBits_injective {b : ℕ} (hp : p ≤ 2 ^ b) : Function.Injective (pointBits W b) := by
  have hval : ∀ x : ZMod p, ofBits (toBits b x.val) = x.val := fun x ↦
    ofBits_toBits ((ZMod.val_lt x).trans_le hp)
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hP
  · rfl
  · exact absurd (congrFun hP (.inl ())) (by simp [pointBits])
  · exact absurd (congrFun hP (.inl ())) (by simp [pointBits])
  · have hx : toBits b x.val = toBits b x'.val := funext fun i ↦ congrFun hP (.inr (.inl i))
    have hy : toBits b y.val = toBits b y'.val := funext fun i ↦ congrFun hP (.inr (.inr i))
    have hx' := ZMod.val_injective p <| (hval x).symm.trans ((congrArg ofBits hx).trans (hval x'))
    have hy' := ZMod.val_injective p <| (hval y).symm.trans ((congrArg ofBits hy).trans (hval y'))
    subst hx' hy'
    rfl

/-! ### Coordinates -/

/-- The coordinates `(ι, x, y)` of a point: `(1, 0, 0)` for the identity. -/
def coords : Points W → Fin 3 → ZMod p
  | .zero => ![1, 0, 0]
  | .some x y _ => ![0, x, y]

/-- The bits read off coordinates: the lowest bit of `ι`, and the bits of `x` and `y`. -/
def coordBits (b : ℕ) (c : Fin 3 → ZMod p) : PtIdx b → Bool :=
  Sum.elim (fun _ ↦ (c 0).val.testBit 0) (Sum.elim (toBits b (c 1).val) (toBits b (c 2).val))

theorem pointBits_eq_coordBits (b : ℕ) (P : Points W) :
    pointBits W b P = coordBits b (coords W P) := by
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  rcases P with _ | ⟨x, y, h⟩ <;> funext k <;> rcases k with _ | i | i <;>
    simp [pointBits, coordBits, coords, h1, toBits]

variable [W.IsShortNF]

theorem valid_of_eq {r : Fin 3 → Fin 3 → ZMod p} {t : Fin 3} {P : Points W}
    (h : r t = coords W P) : Valid W.a₄ r W.a₆ t := by
  unfold Valid
  rw [h]
  rcases P with _ | ⟨x, y, hP⟩
  · simp [coords]
  · have he := (WeierstrassCurve.Affine.equation_iff x y).1 hP.1
    simp only [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF] at he
    simp only [coords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, one_mul, true_and]
    linear_combination he

variable [W.IsElliptic]

theorem exists_coords_of_valid {r : Fin 3 → Fin 3 → ZMod p} {t : Fin 3}
    (h : Valid W.a₄ r W.a₆ t) : ∃ P : Points W, r t = coords W P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hι : r t 0 = 0 ∨ r t 0 = 1 := by
    have : r t 0 * (r t 0 - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h)
  rcases hι with h0 | h0
  · rw [h0, sub_zero, one_mul] at h4
    have he : W.toAffine.Equation (r t 1) (r t 2) := by
      rw [WeierstrassCurve.Affine.equation_iff, W.a₁_of_isShortNF, W.a₂_of_isShortNF,
        W.a₃_of_isShortNF]
      linear_combination h4
    refine ⟨.some _ _ (WeierstrassCurve.Affine.equation_iff_nonsingular.1 he), ?_⟩
    funext c
    fin_cases c <;> simp [coords, h0]
  · rw [h0, one_mul] at h2 h3
    refine ⟨0, ?_⟩
    funext c
    fin_cases c <;> simp [coords, h0, h2, h3]

/-- The coordinates of `P₁, P₂, P₁ + P₂`. -/
def ptsCoords (P Q : Points W) : Fin 3 → Fin 3 → ZMod p :=
  ![coords W P, coords W Q, coords W (P + Q)]

omit [W.IsElliptic] in
/-- **The multiplexer computes the group law.** -/
theorem muxv_eq {r : Fin 3 → Fin 3 → ZMod p} {P Q : Points W} (h0 : r 0 = coords W P)
    (h1 : r 1 = coords W Q) : muxv W.a₄ r = coords W (P + Q) := by
  have e₀ : ∀ c, r 0 c = coords W P c := fun c ↦ congrFun h0 c
  have e₁ : ∀ c, r 1 c = coords W Q c := fun c ↦ congrFun h1 c
  have hneg : ∀ x y : ZMod p, W.toAffine.negY x y = -y := fun x y ↦ by
    simp
  have hz : (.zero : Points W) = 0 := rfl
  funext c
  simp only [muxv, muxι, muxX, muxY, s2v, c12v, s3v, s4v, s5v, X3v, Y3v, lamv, numv, dxv, syv,
    tyv, e₀, e₁]
  rcases P with _ | ⟨x₁, y₁, hP⟩ <;> rcases Q with _ | ⟨x₂, y₂, hQ⟩
  · rw [hz, zero_add]
    fin_cases c <;> simp [coords]
  · rw [hz, zero_add]
    fin_cases c <;> simp [coords]
  · rw [hz, add_zero]
    fin_cases c <;> simp [coords]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = W.toAffine.negY x₂ y₂
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
      rw [hneg] at hy
      have hs : y₁ + y₂ = 0 := by rw [hy]; ring
      fin_cases c <;> simp [coords, zt, hx, hs]
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy]
      have hl := W.toAffine.slope_of_Y_ne hx hy
      rw [hneg] at hy hl
      have hs : y₁ + y₂ ≠ 0 := fun h ↦ hy (by linear_combination h)
      have hl' : W.toAffine.slope x₁ x₂ y₁ y₂ = (3 * (x₁ * x₁) + W.a₄) * (y₁ + y₁)⁻¹ := by
        rw [hl, W.a₁_of_isShortNF, W.a₂_of_isShortNF, div_eq_mul_inv]
        ring
      subst hx
      fin_cases c <;>
        simp [coords, zt, hs, hl', WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.addX] <;> ring
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    have hl := W.toAffine.slope_of_X_ne (y₁ := y₁) (y₂ := y₂) hx
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    fin_cases c <;>
      simp [coords, zt, hd, hl, div_eq_mul_inv, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.addX] <;> ring

/-! ### The encoding -/

/-- The wiring of the interface into the variables of `addCs`: the identity bit of point `t` is
the lowest bit of `ι t`, its coordinates are the words `x t` and `y t`. -/
def wire (b : ℕ) (hb : 0 < b) : Fin 3 × PtIdx b ↪ AV × Fin b where
  toFun
    | (t, .inl _) => (.ι t, ⟨0, hb⟩)
    | (t, .inr (.inl i)) => (.x t, i)
    | (t, .inr (.inr i)) => (.y t, i)
  inj' := by
    rintro ⟨t, _ | i | i⟩ ⟨t', _ | i' | i'⟩ h <;> simp_all

/-- The field values of the words of an assignment. -/
def fieldVal {b : ℕ} (x : AV × Fin b → Bool) (j : AV) : ZMod p :=
  (wordVal x j : ZMod p)

/-- The canonical bits of field values. -/
def bitsOf (b : ℕ) (v : AV → ZMod p) : AV × Fin b → Bool :=
  fun ji ↦ toBits b (v ji.1).val ji.2

theorem wordVal_bitsOf {b : ℕ} (hpb : p < 2 ^ b) (v : AV → ZMod p) (j : AV) :
    wordVal (bitsOf b v) j = (v j).val := by
  have h : (v j).val < 2 ^ b := (ZMod.val_lt (v j)).trans hpb
  unfold wordVal bitsOf
  exact ofBits_toBits h

theorem wordVal_bitsOf_lt {b : ℕ} (hpb : p < 2 ^ b) (v : AV → ZMod p) (j : AV) :
    wordVal (bitsOf b v) j < p := by
  rw [wordVal_bitsOf hpb]
  exact ZMod.val_lt _

theorem fieldVal_bitsOf {b : ℕ} (hpb : p < 2 ^ b) (v : AV → ZMod p) :
    fieldVal (bitsOf b v) = v := funext fun j ↦ by
  rw [fieldVal, wordVal_bitsOf hpb, ZMod.natCast_zmod_val]

theorem coordsOf_ia (a c : ZMod p) (r : Fin 3 → Fin 3 → ZMod p) : coordsOf (ia a r c) = r := by
  funext t k
  fin_cases t <;> fin_cases k <;> rfl

theorem comp_wire {b : ℕ} (hb : 0 < b) {x : AV × Fin b → Bool} (hx : ∀ j, wordVal x j < p) :
    x ∘ wire b hb = fun tk ↦ coordBits b (coordsOf (fieldVal (p := p) x) tk.1) tk.2 := by
  have hb' : ∀ j i, toBits b (wordVal x j) i = x (j, i) := fun j i ↦
    congrFun (toBits_ofBits fun i ↦ x (j, i)) i
  have hv : ∀ j, (fieldVal (p := p) x j).val = wordVal x j := fun j ↦
    ZMod.val_natCast_of_lt (hx j)
  funext ⟨t, k⟩
  rcases k with _ | i | i
  · simp only [Function.comp_apply, wire, coordBits, Sum.elim_inl,
      coordsOf, AV.pc, Matrix.cons_val_zero, hv]
    exact (hb' _ ⟨0, hb⟩).symm
  · simp only [Function.comp_apply, wire, coordBits, Sum.elim_inr,
      Sum.elim_inl, coordsOf, AV.pc, Matrix.cons_val_one, hv]
    exact (hb' _ i).symm
  · simp only [Function.comp_apply, wire, coordBits, Sum.elim_inr,
      coordsOf, AV.pc, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hv]
    exact (hb' _ i).symm

/-- **The solutions of the point-addition gadgets** are the canonical assignments whose values
are the intended values for some pair of points. -/
theorem holds_addGadgets_iff {b : ℕ} (hpb : p < 2 ^ b) (x : AV × Fin b → Bool) :
    (∀ k, (ModConstraint.gadgets p b (addCs W.a₄.val W.a₆.val) k).Holds x) ↔
      (∀ j, wordVal x j < p) ∧
        ∃ P Q : Points W, fieldVal x = ia W.a₄ (ptsCoords W P Q) W.a₆ := by
  have hs := sys_iff (a₄ := W.a₄.val) (a₆ := W.a₆.val) (v := fieldVal (p := p) x)
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hs
  rw [ModConstraint.holds_gadgets hpb]
  refine and_congr_right fun _ ↦ ?_
  rw [show (∀ c ∈ addCs W.a₄.val W.a₆.val, c.Holds p (wordVal x)) ↔
      ∀ c ∈ addCs W.a₄.val W.a₆.val, HoldsF (fieldVal (p := p) x) c from
    forall₂_congr fun c _ ↦ holds_iff_holdsF _ c, hs]
  constructor
  · rintro ⟨hv, h0, h1, hm⟩
    obtain ⟨P, hP⟩ := exists_coords_of_valid W h0
    obtain ⟨Q, hQ⟩ := exists_coords_of_valid W h1
    refine ⟨P, Q, ?_⟩
    have hc : coordsOf (fieldVal (p := p) x) = ptsCoords W P Q := by
      funext t
      fin_cases t
      exacts [hP, hQ, hm.trans (muxv_eq W hP hQ)]
    rw [← hc]
    exact hv
  · rintro ⟨P, Q, hv⟩
    have hc : coordsOf (fieldVal (p := p) x) = ptsCoords W P Q := by
      rw [hv, coordsOf_ia]
    rw [hc]
    exact ⟨hv, valid_of_eq W rfl, valid_of_eq W rfl, (muxv_eq W rfl rfl).symm⟩

theorem lang_addGadgets {b : ℕ} (hb : 0 < b) (hpb : p < 2 ^ b) :
    Gadget.lang (wire b hb) (ModConstraint.gadgets p b (addCs W.a₄.val W.a₆.val)) =
      addLang W b := by
  have hbits : ∀ P Q : Points W, (fun tk : Fin 3 × PtIdx b ↦
      coordBits b (ptsCoords W P Q tk.1) tk.2) = pointsBits W b ![P, Q, P + Q] := by
    intro P Q
    funext ⟨t, k⟩
    fin_cases t <;> simp [pointsBits, ptsCoords, pointBits_eq_coordBits]
  ext w
  constructor
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨hcan, P, Q, hv⟩ := (holds_addGadgets_iff W hpb x).1 hx
    refine ⟨P, Q, ?_⟩
    rw [comp_wire hb hcan, hv, coordsOf_ia, hbits]
  · rintro ⟨P, Q, rfl⟩
    have hcan := wordVal_bitsOf_lt (b := b) hpb (ia W.a₄ (ptsCoords W P Q) W.a₆)
    have hv := fieldVal_bitsOf (b := b) hpb (ia W.a₄ (ptsCoords W P Q) W.a₆)
    refine ⟨bitsOf b (ia W.a₄ (ptsCoords W P Q) W.a₆), ?_,
      (holds_addGadgets_iff W hpb _).2 ⟨hcan, P, Q, hv⟩⟩
    rw [comp_wire hb hcan, hv, coordsOf_ia, hbits]

theorem addGadgets_det {b : ℕ} (hb : 0 < b) (hpb : p < 2 ^ b) (x x' : AV × Fin b → Bool)
    (hx : ∀ k, (ModConstraint.gadgets p b (addCs W.a₄.val W.a₆.val) k).Holds x)
    (hx' : ∀ k, (ModConstraint.gadgets p b (addCs W.a₄.val W.a₆.val) k).Holds x')
    (he : x ∘ wire b hb = x' ∘ wire b hb) : x = x' := by
  obtain ⟨hcan, P, Q, hv⟩ := (holds_addGadgets_iff W hpb x).1 hx
  obtain ⟨hcan', P', Q', hv'⟩ := (holds_addGadgets_iff W hpb x').1 hx'
  rw [comp_wire hb hcan, comp_wire hb hcan', hv, hv', coordsOf_ia, coordsOf_ia] at he
  have hinj := pointBits_injective W (b := b) hpb.le
  have hP : P = P' := hinj <| by
    have := congrFun he
    funext k
    simpa [ptsCoords, pointBits_eq_coordBits] using this (0, k)
  have hQ : Q = Q' := hinj <| by
    have := congrFun he
    funext k
    simpa [ptsCoords, pointBits_eq_coordBits] using this (1, k)
  subst hP hQ
  have hval : wordVal x = wordVal x' := funext fun j ↦ by
    have := congrArg ZMod.val (congrFun (hv.trans hv'.symm) j)
    rwa [fieldVal, fieldVal, ZMod.val_natCast_of_lt (hcan j),
      ZMod.val_natCast_of_lt (hcan' j)] at this
  funext ⟨j, i⟩
  rw [← congrFun (toBits_ofBits fun i ↦ x (j, i)) i,
    ← congrFun (toBits_ofBits fun i ↦ x' (j, i)) i]
  exact congrArg (fun n ↦ toBits b n i) (congrFun hval j)

/-- **Point addition** (the circuit `C_+` in the proof of Corollary 2). -/
theorem addLang_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ (p b : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsShortNF]
      [W.IsElliptic], 3 < p → p < 2 ^ b →
      HasParsimoniousEncoding (addLang W b) (C * (b + 1)) (C * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, h⟩ := ModConstraint.hasParsimoniousEncoding_gadgets
  set N : ℝ := (addCs 0 0).length + Fintype.card AV + 1
  have hN : (1 : ℝ) ≤ N := by
    simp only [N]
    have : (0 : ℝ) ≤ (addCs 0 0).length + Fintype.card AV := by positivity
    linarith
  refine ⟨max C (C * N), fun p b _ W _ _ hp hpb ↦ ?_⟩
  have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ by subst h; omega
  have hlen : ((addCs W.a₄.val W.a₆.val).length : ℝ) = (addCs 0 0).length := by
    simp [addCs, validCs, zeroTestCs]
  have := h p b (addCs W.a₄.val W.a₆.val) (wire b hb) (by omega) hpb
    (addGadgets_det W hb hpb)
  rw [lang_addGadgets W hb hpb, hlen] at this
  exact this.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ### Sums of points -/

/-- The global positions of the sum gadgets: the summands `A_i`, then the partial sums `T_i`. -/
abbrev SumPos (b m : ℕ) : Type :=
  Fin m × PtIdx b ⊕ Fin (m + 1) × PtIdx b

/-- The wiring of the addition gadget `T_i + A_i = T_{i+1}`. -/
def sumWire {b m : ℕ} (i : Fin m) : Fin 3 → PtIdx b → SumPos b m :=
  ![fun k ↦ .inr (i.castSucc, k), fun k ↦ .inl (i, k), fun k ↦ .inr (i.succ, k)]

/-- The gadgets of a sum: `T_0 = O`, and `T_i + A_i = T_{i+1}`. -/
def sumGadgets (b m : ℕ) : Option (Fin m) → Gadget (SumPos b m)
  | none => { I := PtIdx b, φ := fun k ↦ .inr (0, k), L := {pointBits W b 0} }
  | some i => { I := Fin 3 × PtIdx b, φ := fun sk ↦ sumWire i sk.1 sk.2, L := addLang W b }

/-- The interface of a sum: the summands, and `R = T_m`. -/
def sumIface (b m : ℕ) : Fin (m + 1) × PtIdx b ↪ SumPos b m where
  toFun jk := Fin.lastCases (.inr (Fin.last m, jk.2)) (fun i ↦ .inl (i, jk.2)) jk.1
  inj' := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;>
      simp_all [Fin.lastCases_last, Fin.lastCases_castSucc]

theorem sumIface_apply {b m : ℕ} (jk : Fin (m + 1) × PtIdx b) :
    sumIface b m jk = Fin.lastCases (.inr (Fin.last m, jk.2)) (fun i ↦ .inl (i, jk.2)) jk.1 :=
  rfl

/-- The assignment of a sum with summands `Q`. -/
def sumBits {b m : ℕ} (Q : Fin m → Points W) : SumPos b m → Bool :=
  Sum.elim (fun ik ↦ pointBits W b (Q ik.1) ik.2)
    fun ik ↦ pointBits W b (Fin.partialSum Q ik.1) ik.2

omit [W.IsShortNF] [W.IsElliptic] in
theorem partialSum_last {m : ℕ} (Q : Fin m → Points W) :
    Fin.partialSum Q (Fin.last m) = ∑ i, Q i := by
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]

omit [W.IsShortNF] [W.IsElliptic] in
theorem sumBits_comp {b m : ℕ} (Q : Fin m → Points W) :
    sumBits W Q ∘ sumIface b m = pointsBits W b (Fin.snoc Q (∑ i, Q i)) := by
  funext ⟨j, k⟩
  induction j using Fin.lastCases with
  | last => simp [sumIface_apply, sumBits, pointsBits, partialSum_last]
  | cast i => simp [sumIface_apply, sumBits, pointsBits]

omit [W.IsShortNF] [W.IsElliptic] in
theorem holds_sumGadgets_iff {b m : ℕ} (hpb : p ≤ 2 ^ b) (x : SumPos b m → Bool) :
    (∀ k, (sumGadgets W b m k).Holds x) ↔ ∃ Q : Fin m → Points W, x = sumBits W Q := by
  constructor
  · intro hx
    have hT0 : ∀ k, x (.inr (0, k)) = pointBits W b 0 k := fun k ↦ congrFun (hx none) k
    have hadd : ∀ i : Fin m, ∃ P Q : Points W,
        (∀ k, x (.inr (i.castSucc, k)) = pointBits W b P k) ∧
        (∀ k, x (.inl (i, k)) = pointBits W b Q k) ∧
        ∀ k, x (.inr (i.succ, k)) = pointBits W b (P + Q) k := fun i ↦ by
      obtain ⟨P, Q, h⟩ := hx (some i)
      exact ⟨P, Q, fun k ↦ congrFun h (0, k), fun k ↦ congrFun h (1, k),
        fun k ↦ congrFun h (2, k)⟩
    choose P Q h0 h1 h2 using hadd
    have hT : ∀ i : Fin (m + 1), ∀ k, x (.inr (i, k)) = pointBits W b (Fin.partialSum Q i) k := by
      intro i
      induction i using Fin.induction with
      | zero => simpa using hT0
      | succ i ih =>
        have hP : P i = Fin.partialSum Q i.castSucc :=
          pointBits_injective W hpb (funext fun k ↦ (h0 i k).symm.trans (ih k))
        intro k
        rw [h2, hP, Fin.partialSum_succ]
    refine ⟨Q, funext ?_⟩
    rintro (⟨i, k⟩ | ⟨i, k⟩)
    · exact h1 i k
    · exact hT i k
  · rintro ⟨Q, rfl⟩ (_ | i)
    · funext k
      exact congrFun (congrArg (pointBits W b) (Fin.partialSum_zero Q)) k
    · refine ⟨Fin.partialSum Q i.castSucc, Q i, funext ?_⟩
      rintro ⟨s, k⟩
      fin_cases s
      · rfl
      · rfl
      · change pointBits W b (Fin.partialSum Q i.succ) k =
          pointBits W b (Fin.partialSum Q i.castSucc + Q i) k
        rw [Fin.partialSum_succ]

omit [W.IsShortNF] [W.IsElliptic] in
theorem lang_sumGadgets {b m : ℕ} (hpb : p ≤ 2 ^ b) :
    Gadget.lang (sumIface b m) (sumGadgets W b m) = sumLang W b m := by
  ext w
  constructor
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨Q, rfl⟩ := (holds_sumGadgets_iff W hpb x).1 hx
    exact ⟨Q, sumBits_comp W Q⟩
  · rintro ⟨Q, rfl⟩
    exact ⟨sumBits W Q, sumBits_comp W Q, (holds_sumGadgets_iff W hpb _).2 ⟨Q, rfl⟩⟩

omit [W.IsShortNF] [W.IsElliptic] in
theorem sumGadgets_det {b m : ℕ} (hpb : p ≤ 2 ^ b) (x x' : SumPos b m → Bool)
    (hx : ∀ k, (sumGadgets W b m k).Holds x) (hx' : ∀ k, (sumGadgets W b m k).Holds x')
    (he : x ∘ sumIface b m = x' ∘ sumIface b m) : x = x' := by
  obtain ⟨Q, rfl⟩ := (holds_sumGadgets_iff W hpb x).1 hx
  obtain ⟨Q', rfl⟩ := (holds_sumGadgets_iff W hpb x').1 hx'
  rw [sumBits_comp, sumBits_comp] at he
  have hQ : Q = Q' := funext fun i ↦ pointBits_injective W hpb <| funext fun k ↦ by
    simpa [pointsBits] using congrFun he (i.castSucc, k)
  rw [hQ]

/-- **Sums of points**. -/
theorem sumLang_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ (p b m : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsShortNF]
      [W.IsElliptic], 3 < p → p < 2 ^ b →
      HasParsimoniousEncoding (sumLang W b m) (C * (m + 1) * (b + 1))
        (C * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₁, h₁⟩ := addLang_hasParsimoniousEncoding
  set C₂ := max C₁ 6
  have hC₁ : C₁ ≤ C₂ := le_max_left _ _
  have hC₆ : 6 ≤ C₂ := le_max_right _ _
  refine ⟨4 + 9 * C₂, fun p b m _ W _ _ hp hpb ↦ ?_⟩
  have hr := one_le_add_one_rpow b
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h := Gadget.hasParsimoniousEncoding_lang (s := fun _ ↦ C₂ * ((b : ℝ) + 1))
    (δ := (4 + 9 * C₂) * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) (sumIface b m) (sumGadgets W b m)
    (by
      rintro (_ | i)
      · refine (hasParsimoniousEncoding_const (pointBits W b 0)).mono ?_ (by nlinarith)
        simp only [PtIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
        push_cast
        nlinarith
      · exact (h₁ p b W hp hpb).mono (mul_le_mul_of_nonneg_right hC₁ (by positivity))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (by nlinarith) (sumGadgets_det W hpb.le)
  rw [lang_sumGadgets W hpb.le] at h
  refine h.mono ?_ le_rfl
  simp only [SumPos, PtIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
  push_cast
  nlinarith [mul_nonneg hm hb, mul_nonneg (mul_nonneg hm hb) (by linarith : (0 : ℝ) ≤ C₂)]

end EC

end ECDLog

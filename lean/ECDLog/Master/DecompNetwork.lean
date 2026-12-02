import ECDLog.BTN.Normalize
import ECDLog.Encodings.ModArith
import ECDLog.Master.Basic

/-!
# Networks for the master decomposition language

An addition gadget joins each partial sum to the next. The endpoints of the chain are fixed
to zero and the target. Each summand has a separate affine-hash test. The modulus has `ℓ + 1`
bits (`ModulusFits`), so the test computes the hash with modular-arithmetic gadgets and has degree
`O(ℓ^(3/4))` (`factorBaseLang_hasCompactEncoding`).
-/

namespace ECDLog.Master

variable {G : Type*} [AddCommMonoid G] {ℓ m h : ℕ}

/-- The interface bits of a tuple of summands. -/
def tupleBits (rep : G → Fin ℓ → Bool) (A : Fin m → G) : Fin m × Fin ℓ → Bool :=
  fun p ↦ rep (A p.1) p.2

/-- The words representing decompositions of the fixed target. -/
def decompLang (rep : G → Fin ℓ → Bool) (σ : Seed m h) (τ : ℕ) (R : G) :
    Set (Fin m × Fin ℓ → Bool) :=
  {w | ∃ A ∈ decompSet rep σ τ R, tupleBits rep A = w}

private abbrev Wire (m ℓ : ℕ) := (Fin m × Fin ℓ) ⊕ (Fin (m + 1) × Fin ℓ)

private abbrev Gate (m : ℕ) := Bool ⊕ (Fin m ⊕ Fin m)

/-- The affine-hash test on one represented word. -/
def factorBaseLang (σ : (ZMod h)ˣ × ZMod h) (τ ℓ : ℕ) : Set (Fin ℓ → Bool) :=
  {w | hash σ (ofBits w : ZMod h) < τ}

/-! ### Modular-arithmetic hash gadget -/

/-- The variables are the input, the two seed constants, the product, and the hash output. -/
private def hashConstraints (σ : (ZMod h)ˣ × ZMod h) : List (ModConstraint (Fin 5)) :=
  [.const 1 (σ.1 : ZMod h).val, .const 2 σ.2.val, .mul 1 0 3, .add 3 2 4]

private def hashGadgets (σ : (ZMod h)ˣ × ZMod h) (τ ℓ : ℕ) :
    (Fin (hashConstraints σ).length ⊕ Fin 5) ⊕ Bool → Gadget (Fin 5 × Fin (ℓ + 1))
  | .inl k => ModConstraint.gadgets h (ℓ + 1) (hashConstraints σ) k
  | .inr false => { I := Unit, φ := fun _ ↦ (0, Fin.last ℓ), L := {fun _ ↦ false} }
  | .inr true => { I := Fin (ℓ + 1), φ := fun i ↦ (4, i), L := ltConstLang (min τ h) (ℓ + 1) }

private def hashInterface (ℓ : ℕ) : Fin ℓ ↪ Fin 5 × Fin (ℓ + 1) :=
  ⟨fun i ↦ (0, i.castSucc), fun _ _ he ↦ Fin.castSucc_injective _ (congrArg Prod.snd he)⟩

private theorem hashGadgets_lang [NeZero h] (σ : (ZMod h)ˣ × ZMod h) (τ ℓ : ℕ)
    (hlo : 2 ^ ℓ ≤ h) (hhi : h < 2 ^ (ℓ + 1)) :
    Gadget.lang (hashInterface ℓ) (hashGadgets σ τ ℓ) = factorBaseLang σ τ ℓ := by
  ext w
  constructor
  · rintro ⟨x, rfl, hx⟩
    have hz : x (0, Fin.last ℓ) = false := congrFun (hx (.inr false)) ()
    have htest : wordVal x 4 < min τ h := hx (.inr true)
    obtain ⟨hcan, hcs⟩ := (ModConstraint.holds_gadgets hhi).1 fun k ↦ hx (.inl k)
    have hinput : wordVal x 0 = ofBits (x ∘ hashInterface ℓ) := by
      unfold wordVal
      rw [ofBits_castSucc]
      simp [hashInterface, hz]
      rfl
    simp only [hashConstraints, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, ModConstraint.Holds, ← ZMod.natCast_eq_natCast_iff'] at hcs
    obtain ⟨hα, hβ, hmul, hadd⟩ := hcs
    push_cast at hmul hadd
    have hout : (wordVal x 4 : ZMod h) =
        (σ.1 : ZMod h) * (ofBits (x ∘ hashInterface ℓ) : ZMod h) + σ.2 := by
      rw [← hadd, ← hmul, hα, hβ, hinput, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    change hash σ (ofBits (x ∘ hashInterface ℓ) : ZMod h) < τ
    rw [hash, ← hout, ZMod.val_natCast_of_lt (hcan 4)]
    exact htest.trans_le (min_le_left _ _)
  · intro hw
    let a : ZMod h := ofBits w
    let vals : Fin 5 → ℕ :=
      ![ofBits w, (σ.1 : ZMod h).val, σ.2.val, ((σ.1 : ZMod h) * a).val, hash σ a]
    have hcan (j : Fin 5) : vals j < h := by
      have hw' := (ofBits_lt_two_pow w).trans_le hlo
      fin_cases j <;> simp [vals, hash, hw', ZMod.val_lt]
    let x : Fin 5 × Fin (ℓ + 1) → Bool := fun p ↦ toBits (ℓ + 1) (vals p.1) p.2
    have hval : wordVal x = vals := funext fun j ↦ ofBits_toBits ((hcan j).trans hhi)
    have hpad : (fun i ↦ x (0, i)) = Fin.snoc w false := by
      have he : ofBits (Fin.snoc w false) = ofBits w := by
        rw [ofBits_castSucc]
        simp
      change toBits (ℓ + 1) (ofBits w) = _
      rw [← he, toBits_ofBits]
    refine ⟨x, funext fun i ↦ ?_, ?_⟩
    · exact (congrFun hpad i.castSucc).trans (Fin.snoc_castSucc ..)
    · rintro (k | (_|_))
      · refine (ModConstraint.holds_gadgets hhi).2 ⟨?_, ?_⟩ k
        · rw [hval]
          exact hcan
        · rw [hval]
          simp only [hashConstraints, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
            implies_true, and_true, ModConstraint.Holds, ← ZMod.natCast_eq_natCast_iff']
          simp [vals, a, hash]
      · funext i
        cases i
        exact (congrFun hpad (Fin.last ℓ)).trans (Fin.snoc_last ..)
      · change wordVal x 4 < min τ h
        rw [hval]
        exact lt_min hw (hcan 4)

/-- The affine-hash language has linear size and degree of order `ℓ^(3/4)` when the modulus
fits in one extra bit. -/
theorem factorBaseLang_hasCompactEncoding :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ (ℓ h τ : ℕ) [NeZero h], 2 ≤ h → 2 ^ ℓ ≤ h →
      h < 2 ^ (ℓ + 1) → ∀ σ : (ZMod h)ˣ × ZMod h,
      HasEncoding (factorBaseLang σ τ ℓ) (C * (ℓ + 2)) (C * ((ℓ : ℝ) + 2) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁, hmod⟩ := ModConstraint.gadgets_hasParsimoniousEncoding
  obtain ⟨C₂, hlt⟩ := ltConst_hasParsimoniousEncoding
  let K := max C₁ C₂
  have hK : 3 ≤ K := hC₁.trans (le_max_left _ _)
  refine ⟨5 + 99 * K, by linarith, fun ℓ h τ _ hh hlo hhi σ ↦ ?_⟩
  let d := ℓ + 1
  let δ : ℝ := K * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)
  have hδ : K ≤ δ := le_mul_of_one_le_right (by linarith) (one_le_add_one_rpow d)
  have hG := Gadget.hasEncoding_lang (s := fun _ ↦ K * ((d : ℝ) + 1)) (δ := δ)
    (hashInterface ℓ) (hashGadgets σ τ ℓ) (by
      rintro (k | (_|_))
      · exact (hmod _ _ _ hh hhi k).hasEncoding.mono
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (hasParsimoniousEncoding_const (fun _ : Unit ↦ false)).hasEncoding.mono
          (by simp; nlinarith [mul_nonneg (show 0 ≤ K by linarith) (Nat.cast_nonneg (α := ℝ) d)])
          (hK.trans hδ)
      · exact (hlt _ _ ((min_le_right _ _).trans_lt hhi)).hasEncoding.mono
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          ((le_max_right _ _).trans hδ))
    (hK.trans hδ)
  rw [hashGadgets_lang σ τ ℓ hlo hhi] at hG
  refine hG.mono ?_ ?_
  · have hc : Fintype.card ((Fin (hashConstraints σ).length ⊕ Fin 5) ⊕ Bool) = 11 := by
      simp [hashConstraints]
    rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_fin, d]
    push_cast
    nlinarith
  · have hpow : ((d : ℝ) + 1) ^ (3 / 4 : ℝ) = ((ℓ : ℝ) + 2) ^ (3 / 4 : ℝ) := by
      congr 1
      simp [d]
      ring
    rw [show δ = K * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) from rfl, hpow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private def gadgets (rep : G → Fin ℓ → Bool) (σ : Seed m h) (τ : ℕ) (R : G) :
    Gate m → Gadget (Wire m ℓ)
  | .inl false => { I := Fin ℓ, φ := fun b ↦ .inr (0, b), L := {rep 0} }
  | .inl true => { I := Fin ℓ, φ := fun b ↦ .inr (Fin.last m, b), L := {rep R} }
  | .inr (.inl i) =>
    { I := Fin 3 × Fin ℓ
      φ := fun p ↦ ![Sum.inr (i.castSucc, p.2), Sum.inl (i, p.2), Sum.inr (i.succ, p.2)] p.1
      L := groupOpLang rep }
  | .inr (.inr i) =>
    { I := Fin ℓ, φ := fun b ↦ .inl (i, b), L := factorBaseLang (σ i) τ ℓ }

private theorem partialSum_last (A : Fin m → G) :
    Fin.partialSum A (Fin.last m) = ∑ i, A i := by
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]

private theorem lang_gadgets (rep : G → Fin ℓ → Bool) (hrep : Function.Injective rep)
    (σ : Seed m h) (τ : ℕ) (R : G) :
    Gadget.lang Function.Embedding.inl (gadgets rep σ τ R) = decompLang rep σ τ R := by
  ext w
  constructor
  · rintro ⟨x, rfl, hx⟩
    have hzero : (fun b ↦ x (.inr (0, b))) = rep 0 := hx (.inl false)
    have htarget : (fun b ↦ x (.inr (Fin.last m, b))) = rep R := hx (.inl true)
    have hadd : ∀ i : Fin m, ∃ P A : G,
        (fun b ↦ x (.inr (i.castSucc, b))) = rep P ∧
        (fun b ↦ x (.inl (i, b))) = rep A ∧
        (fun b ↦ x (.inr (i.succ, b))) = rep (P + A) := fun i ↦ by
      obtain ⟨P, A, hi⟩ := hx (.inr (.inl i))
      exact ⟨P, A, funext fun b ↦ congrFun hi (0, b),
        funext fun b ↦ congrFun hi (1, b), funext fun b ↦ congrFun hi (2, b)⟩
    choose P A hin ha hout using hadd
    have hs : ∀ i : Fin (m + 1), (fun b ↦ x (.inr (i, b))) = rep (Fin.partialSum A i) := by
      intro i
      induction i using Fin.induction with
      | zero => simpa only [Fin.partialSum_zero] using hzero
      | succ i ih =>
        have hp : P i = Fin.partialSum A i.castSucc := hrep ((hin i).symm.trans ih)
        rw [hout, hp, Fin.partialSum_succ]
    refine ⟨A, ⟨fun i ↦ ?_, ?_⟩, funext fun ⟨i, b⟩ ↦ (congrFun (ha i) b).symm⟩
    · have hf : (fun b ↦ x (.inl (i, b))) ∈ factorBaseLang (σ i) τ ℓ := hx (.inr (.inr i))
      rw [ha] at hf
      exact hf
    · simpa only [partialSum_last] using hrep ((hs (Fin.last m)).symm.trans htarget)
  · rintro ⟨A, ⟨hA, hsum⟩, rfl⟩
    let x : Wire m ℓ → Bool := Sum.elim (tupleBits rep A)
      (fun p ↦ rep (Fin.partialSum A p.1) p.2)
    refine ⟨x, rfl, ?_⟩
    rintro ((_|_) | (i | i))
    · change (fun b ↦ rep (Fin.partialSum A 0) b) = rep 0
      rw [Fin.partialSum_zero]
    · change (fun b ↦ rep (Fin.partialSum A (Fin.last m)) b) = rep R
      rw [partialSum_last, hsum]
    · refine ⟨Fin.partialSum A i.castSucc, A i, funext ?_⟩
      rintro ⟨j, b⟩
      fin_cases j
      · rfl
      · rfl
      · change rep (Fin.partialSum A i.succ) b = rep (Fin.partialSum A i.castSucc + A i) b
        rw [Fin.partialSum_succ]
    · exact hA i

/-- The constant of `factorBaseLang_hasCompactEncoding`. -/
noncomputable def hashConst : ℝ :=
  factorBaseLang_hasCompactEncoding.choose

theorem three_le_hashConst : 3 ≤ hashConst :=
  factorBaseLang_hasCompactEncoding.choose_spec.1

/-- The modulus `h` has exactly `ℓ + 1` bits, as in the paper, so that the factor-base test can
use the compact gadget. -/
def ModulusFits (ℓ h : ℕ) : Prop :=
  2 ≤ h ∧ 2 ^ ℓ ≤ h ∧ h < 2 ^ (ℓ + 1)

/-- The number of edges of the factor-base test in the decomposition network. -/
noncomputable def factorBaseEdges (ℓ : ℕ) : ℝ :=
  hashConst * (ℓ + 2)

theorem three_mul_le_factorBaseEdges (ℓ : ℕ) : 3 * (ℓ : ℝ) ≤ factorBaseEdges ℓ := by
  unfold factorBaseEdges
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  nlinarith [mul_nonneg (sub_nonneg.2 three_le_hashConst) hℓ, three_le_hashConst]

/-- The degree of the factor-base test in the decomposition network. -/
noncomputable def factorBaseDegree (ℓ : ℕ) : ℕ :=
  ⌈hashConst * ((ℓ : ℝ) + 2) ^ (3 / 4 : ℝ)⌉₊

theorem three_le_factorBaseDegree (ℓ : ℕ) : 3 ≤ factorBaseDegree ℓ := by
  unfold factorBaseDegree
  have hpow : (1 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]) (by norm_num)
  have h3 : (3 : ℝ) ≤ hashConst * ((ℓ : ℝ) + 2) ^ (3 / 4 : ℝ) :=
    three_le_hashConst.trans (le_mul_of_one_le_right (by linarith [three_le_hashConst]) hpow)
  exact_mod_cast h3.trans (Nat.le_ceil _)

/-- The factor-base test as it is built into the decomposition network. -/
theorem factorBaseLang_hasEncoding_factorBase (σ : (ZMod h)ˣ × ZMod h) (τ ℓ : ℕ)
    (hfit : ModulusFits ℓ h) :
    HasEncoding (factorBaseLang σ τ ℓ) (factorBaseEdges ℓ) (factorBaseDegree ℓ) := by
  unfold factorBaseEdges factorBaseDegree
  obtain ⟨h2, hlo, hhi⟩ := hfit
  have : NeZero h := ⟨by omega⟩
  exact (factorBaseLang_hasCompactEncoding.choose_spec.2 ℓ h τ h2 hlo hhi σ).mono le_rfl
    (Nat.le_ceil _)

private theorem decompEncoding_bounds (rep : G → Fin ℓ → Bool)
    (hrep : Function.Injective rep) (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)]
    (σ : Seed m h) (τ : ℕ) (R : G) :
    ∃ H : Encoding _ (decompLang rep σ τ R), H.net.IsMultigraph ∧
      (H.net.numEdges : ℝ) ≤
        m * ℓ + (m + 1) * ℓ + 9 * (6 * ℓ + m * (Γ.net.numEdges + factorBaseEdges ℓ)) ∧
      (H.net.degree : ℝ) ≤ max (Γ.net.degree : ℝ) (factorBaseDegree ℓ : ℝ) ∧
      (0 < m → Γ.net.numEdges ≤ H.net.numEdges) := by
  classical
  let s : Gate m → ℝ := Sum.elim (fun _ ↦ 3 * ℓ)
    (Sum.elim (fun _ ↦ Γ.net.numEdges) (fun _ ↦ factorBaseEdges ℓ))
  let δ : ℝ := max Γ.net.degree (factorBaseDegree ℓ)
  have hδ : 3 ≤ δ :=
    le_trans (by exact_mod_cast three_le_factorBaseDegree ℓ) (le_max_right _ _)
  let g := gadgets rep σ τ R
  let enc : (k : Gate m) → Encoding (g k).I (g k).L
    | .inl false => (hasParsimoniousEncoding_const (rep 0)).choose.toEncoding
    | .inl true => (hasParsimoniousEncoding_const (rep R)).choose.toEncoding
    | .inr (.inl _) => Γ
    | .inr (.inr i) => (factorBaseLang_hasEncoding_factorBase (σ i) τ ℓ Fact.out).choose
  have hsEnc : ∀ k, ((enc k).net.numEdges : ℝ) ≤ s k := by
    rintro ((_|_) | (_ | i))
    · simpa [enc, s] using (hasParsimoniousEncoding_const (rep 0)).choose_spec.1
    · simpa [enc, s] using (hasParsimoniousEncoding_const (rep R)).choose_spec.1
    · exact le_rfl
    · exact (factorBaseLang_hasEncoding_factorBase (σ i) τ ℓ Fact.out).choose_spec.1
  have hdEnc : ∀ k, ((enc k).net.degree : ℝ) ≤ δ := by
    rintro ((_|_) | (_ | i))
    · exact (hasParsimoniousEncoding_const (rep 0)).choose_spec.2.trans hδ
    · exact (hasParsimoniousEncoding_const (rep R)).choose_spec.2.trans hδ
    · exact le_max_left _ _
    · exact (factorBaseLang_hasEncoding_factorBase (σ i) τ ℓ Fact.out).choose_spec.2.trans
        (le_max_right _ _)
  obtain ⟨H, hlo, hsH, hdH⟩ := composeEncoding_bounds
    Function.Embedding.inl (fun k ↦ (g k).φ) enc hsEnc hdEnc hδ
  have hs : ∑ k, s k = 6 * ℓ + m * (Γ.net.numEdges + factorBaseEdges ℓ) := by
    simp [s, Fintype.sum_sum_type]
    ring
  rw [hs] at hsH
  have henc := H.encodes.toMultigraph
  change H.net.toMultigraph.Encodes H.ι (Gadget.lang Function.Embedding.inl g) at henc
  rw [lang_gadgets rep hrep] at henc
  refine ⟨⟨H.net.toMultigraph, H.ι, henc⟩, H.net.isMultigraph_toMultigraph, ?_, ?_, ?_⟩
  · change (H.net.numEdges : ℝ) ≤ _
    simpa [Wire, Fintype.card_prod, Nat.cast_add, Nat.cast_mul] using hsH
  · have hd : (H.net.toMultigraph.degree : ℝ) ≤ max (H.net.degree : ℝ) 1 := by
      exact_mod_cast H.net.degree_toMultigraph_le
    exact hd.trans (max_le hdH (by linarith))
  · intro hm
    exact hlo (.inr (.inl ⟨0, hm⟩))

/-- Compose the addition and factor-base encodings and fix the initial and final sums. -/
theorem decompLang_hasMultigraphEncoding (rep : G → Fin ℓ → Bool)
    (hrep : Function.Injective rep) (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)]
    (σ : Seed m h) (τ : ℕ) (R : G) :
    HasMultigraphEncoding (decompLang rep σ τ R)
      (m * ℓ + (m + 1) * ℓ + 9 * (6 * ℓ + m * (Γ.net.numEdges + factorBaseEdges ℓ)))
      (max Γ.net.degree (factorBaseDegree ℓ)) := by
  obtain ⟨H, hmg, hs, hd, _⟩ := decompEncoding_bounds rep hrep Γ σ τ R
  exact ⟨H, hmg, hs, hd⟩

/-- A decomposition encoding with its isolated vertices merged. -/
noncomputable def decompEncoding {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep)
    (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)] (σ : Seed m h) (τ : ℕ) (R : G) :
    Encoding _ (decompLang rep σ τ R) :=
  (decompEncoding_bounds rep hrep Γ σ τ R).choose.normalize

theorem decompEncoding_isMultigraph {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep)
    (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)] (σ : Seed m h) (τ : ℕ) (R : G) :
    (decompEncoding hrep Γ σ τ R).net.IsMultigraph :=
  BTN.isMultigraph_normalize _ (decompEncoding_bounds rep hrep Γ σ τ R).choose_spec.1

theorem decompEncoding_numEdges_le {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep)
    (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)] (σ : Seed m h) (τ : ℕ) (R : G) :
    ((decompEncoding hrep Γ σ τ R).net.numEdges : ℝ) ≤
      m * ℓ + (m + 1) * ℓ + 9 * (6 * ℓ + m * (Γ.net.numEdges + factorBaseEdges ℓ)) :=
  (decompEncoding_bounds rep hrep Γ σ τ R).choose_spec.2.1

/-- The decomposition network retains all edges of one group-operation gadget whenever
there is at least one summand. -/
theorem decompEncoding_numEdges_ge {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep)
    (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)] (σ : Seed m h) (τ : ℕ) (R : G)
    (hm : 0 < m) :
    Γ.net.numEdges ≤ (decompEncoding hrep Γ σ τ R).net.numEdges :=
  (decompEncoding_bounds rep hrep Γ σ τ R).choose_spec.2.2.2 hm

theorem decompEncoding_degree_le {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep)
    (Γ : Encoding _ (groupOpLang rep)) [Fact (ModulusFits ℓ h)] (σ : Seed m h) (τ : ℕ) (R : G) :
    (decompEncoding hrep Γ σ τ R).net.degree ≤ max Γ.net.degree (factorBaseDegree ℓ) := by
  let henc := decompEncoding_bounds rep hrep Γ σ τ R
  have hbound := henc.choose_spec.2.2.1
  have hdegree : henc.choose.net.degree ≤ max Γ.net.degree (factorBaseDegree ℓ) := by
    exact_mod_cast hbound
  exact henc.choose.net.degree_normalize_le.trans hdegree

end ECDLog.Master

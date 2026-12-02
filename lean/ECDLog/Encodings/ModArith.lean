import ECDLog.Encodings.Words
import ECDLog.Mult.Network
import ECDLog.BTN.Gadget

/-!
# Encodings of modular arithmetic

Lemma 8 and Corollary 1 of the paper. An element of `ℤ/q` is stored
in a `d`-bit word in canonical form, as its residue in `[0, q)`; this requires `q < 2^d`.

The constants are uniform in `q` and `d` (and, for Corollary 1, in the constraint system).

## Main definitions

* `ECDLog.ModArith.addLang`, `ECDLog.ModArith.mulLang`: `x + y ≡ z` and `x y ≡ z` on canonical
  words.
* `ECDLog.ModConstraint`: a constraint `x + y ≡ z`, `x y ≡ z` or `x ≡ c (mod q)`.
* `ECDLog.ModConstraint.lang`: the words `w ∈ (ℤ/q)^{n_w}` that extend to a solution
  `(w, u)` of a constraint system.

## Main results

* `ECDLog.ModArith.add_hasParsimoniousEncoding`, `ECDLog.ModArith.mul_hasParsimoniousEncoding`
  (Lemma 8).
* `ECDLog.ModConstraint.lang_hasEncoding`, `ECDLog.ModConstraint.lang_hasParsimoniousEncoding`
  (Corollary 1).
-/

namespace ECDLog

open Finset

theorem one_le_add_one_rpow (d : ℕ) : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (3 / 4 : ℝ) :=
  Real.one_le_rpow (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) (by norm_num)

/-! ### Basic gadgets -/

/-- The two words of `Fin 2 × Fin d`, as a sum. -/
def finTwoProdEquiv (d : ℕ) : Fin d ⊕ Fin d ≃ Fin 2 × Fin d where
  toFun := Sum.elim (fun i ↦ (0, i)) fun i ↦ (1, i)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro ⟨j, i⟩; fin_cases j <;> simp

/-- `x < c` for a `d`-bit word `x` and a public constant `c`. -/
def ltConstLang (c d : ℕ) : Set (Fin d → Bool) :=
  {v | ofBits v < c}

theorem ltConst_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ c d : ℕ, c < 2 ^ d →
      HasParsimoniousEncoding (ltConstLang c d) (C * (d + 1)) C := by
  obtain ⟨C, hC⟩ := Words.lt_hasParsimoniousEncoding
  refine ⟨max C 1, fun c d hc ↦ ?_⟩
  have h := ((hC d).comap (finTwoProdEquiv d)).langSection (toBits d c)
  have heq : langSection {w | w ∘ (finTwoProdEquiv d).symm ∈ Words.ltLang d} (toBits d c) =
      ltConstLang c d := by
    ext v
    simp [langSection, ltConstLang, Words.ltLang, wordVal, finTwoProdEquiv, ofBits_toBits hc]
  rw [heq] at h
  exact h.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) le_rfl

/-- `u = β q` bitwise, for a bit `β` and a `d`-bit word `u`. -/
def scaleLang (q d : ℕ) : Set (Unit ⊕ Fin d → Bool) :=
  {v | ∀ i, v (.inr i) = (v (.inl ()) && q.testBit i)}

theorem scale_hasParsimoniousEncoding (q d : ℕ) :
    HasParsimoniousEncoding (scaleLang q d) (5 * (d + 1)) 3 := by
  have h := CNet.hasParsimoniousEncoding_ofScopes (t := 2)
    (fun i : Fin d ↦ ![.inl (), .inr i]) (fun i u ↦ u 1 = (u 0 && q.testBit i))
    (ι := Function.Embedding.refl _) (L := scaleLang q d) (fun w ↦ ?_) (fun x _ x' _ h ↦ h)
  · refine h.mono ?_ (by norm_num)
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    push_cast
    linarith
  · simp only [scaleLang, Set.mem_ofPred_eq, CNet.sat_ofScopes, Function.Embedding.coe_refl,
      Function.comp_id]
    exact ⟨fun hw ↦ ⟨w, fun i ↦ by simpa using hw i, rfl⟩,
      fun ⟨x, hx, hxw⟩ i ↦ by subst hxw; simpa using hx i⟩

theorem ofBits_and_testBit {q d : ℕ} (hq : q < 2 ^ d) (β : Bool) :
    ofBits (fun i : Fin d ↦ β && q.testBit i) = if β then q else 0 := by
  cases β
  · simp [ofBits]
  · simp only [Bool.true_and]
    exact ofBits_toBits hq

namespace ModArith

/-- `x + y ≡ z (mod q)` on canonical `d`-bit words. -/
def addLang (q d : ℕ) : Set (Fin 3 × Fin d → Bool) :=
  {w | wordVal w 0 < q ∧ wordVal w 1 < q ∧ wordVal w 2 < q ∧
    (wordVal w 0 + wordVal w 1) % q = wordVal w 2}

/-- `x y ≡ z (mod q)` on canonical `d`-bit words. -/
def mulLang (q d : ℕ) : Set (Fin 3 × Fin d → Bool) :=
  {w | wordVal w 0 < q ∧ wordVal w 1 < q ∧ wordVal w 2 < q ∧
    (wordVal w 0 * wordVal w 1) % q = wordVal w 2}

/-! ### Modular addition -/

/-- The global positions of the modular adder: the words `x, y, z`, the sum `s = x + y`, the bit
`β = [x + y ≥ q]` and the word `β q`. -/
abbrev AddPos (d : ℕ) : Type :=
  (Fin 3 × Fin d) ⊕ Fin (d + 1) ⊕ Unit ⊕ Fin d

/-- The gadgets of the modular adder: `x, y, z < q`, `x + y = s`, `z + β q = s`. -/
def addGadgets (q d : ℕ) : Fin 6 → Gadget (AddPos d) :=
  ![{ I := Fin d, φ := fun i ↦ .inl (0, i), L := ltConstLang q d },
    { I := Fin d, φ := fun i ↦ .inl (1, i), L := ltConstLang q d },
    { I := Fin d, φ := fun i ↦ .inl (2, i), L := ltConstLang q d },
    { I := Fin d ⊕ Fin d ⊕ Fin (d + 1),
      φ := Sum.elim (fun i ↦ .inl (0, i)) (Sum.elim (fun i ↦ .inl (1, i)) fun i ↦ .inr (.inl i)),
      L := Words.addLang d },
    { I := Fin d ⊕ Fin d ⊕ Fin (d + 1),
      φ := Sum.elim (fun i ↦ .inl (2, i))
        (Sum.elim (fun i ↦ .inr (.inr (.inr i))) fun i ↦ .inr (.inl i)),
      L := Words.addLang d },
    { I := Unit ⊕ Fin d,
      φ := Sum.elim (fun _ ↦ .inr (.inr (.inl ()))) fun i ↦ .inr (.inr (.inr i)),
      L := scaleLang q d }]

theorem holds_addGadgets {q d : ℕ} (hqd : q < 2 ^ d) {x : AddPos d → Bool} :
    (∀ k, (addGadgets q d k).Holds x) ↔
      ofBits (fun i ↦ x (.inl (0, i))) < q ∧ ofBits (fun i ↦ x (.inl (1, i))) < q ∧
        ofBits (fun i ↦ x (.inl (2, i))) < q ∧
        ofBits (fun i ↦ x (.inl (0, i))) + ofBits (fun i ↦ x (.inl (1, i))) =
          ofBits (fun i ↦ x (.inr (.inl i))) ∧
        ofBits (fun i ↦ x (.inl (2, i))) + (if x (.inr (.inr (.inl ()))) then q else 0) =
          ofBits (fun i ↦ x (.inr (.inl i))) ∧
        ∀ i, x (.inr (.inr (.inr i))) = (x (.inr (.inr (.inl ()))) && q.testBit i) := by
  constructor
  · intro h
    have h5 : ∀ i, x (.inr (.inr (.inr i))) = (x (.inr (.inr (.inl ()))) && q.testBit i) := h 5
    have h4 : ofBits (fun i ↦ x (.inl (2, i))) + ofBits (fun i ↦ x (.inr (.inr (.inr i)))) =
        ofBits (fun i ↦ x (.inr (.inl i))) := h 4
    rw [show (fun i ↦ x (.inr (.inr (.inr i)))) = fun i : Fin d ↦
      (x (.inr (.inr (.inl ()))) && q.testBit i) from funext h5, ofBits_and_testBit hqd] at h4
    exact ⟨h 0, h 1, h 2, h 3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · change ofBits (fun i ↦ x (.inl (2, i))) + ofBits (fun i ↦ x (.inr (.inr (.inr i)))) =
        ofBits (fun i ↦ x (.inr (.inl i)))
      rw [show (fun i ↦ x (.inr (.inr (.inr i)))) = fun i : Fin d ↦
        (x (.inr (.inr (.inl ()))) && q.testBit i) from funext h5, ofBits_and_testBit hqd]
      exact h4
    · exact h5

theorem lang_addGadgets {q d : ℕ} (hqd : q < 2 ^ d) :
    Gadget.lang Function.Embedding.inl (addGadgets q d) = addLang q d := by
  ext w
  constructor
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨h0, h1, h2, h3, h4, -⟩ := (holds_addGadgets hqd).1 hx
    refine ⟨h0, h1, h2, ?_⟩
    simp only [wordVal, Function.comp_apply, Function.Embedding.inl_apply]
    rw [h3, ← h4]
    split_ifs
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    · rw [add_zero, Nat.mod_eq_of_lt h2]
  · rintro ⟨h0, h1, h2, h3⟩
    -- Guess `s = x + y` and `β = [x + y ≥ q]`.
    have hS : wordVal w 0 + wordVal w 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    refine ⟨Sum.elim w (Sum.elim (toBits (d + 1) (wordVal w 0 + wordVal w 1))
      (Sum.elim (fun _ ↦ decide (q ≤ wordVal w 0 + wordVal w 1))
        fun i ↦ (decide (q ≤ wordVal w 0 + wordVal w 1) && q.testBit i))), rfl,
      (holds_addGadgets hqd).2 ?_⟩
    refine ⟨h0, h1, h2, (ofBits_toBits hS).symm, ?_, fun i ↦ rfl⟩
    change wordVal w 2 + (if decide (q ≤ wordVal w 0 + wordVal w 1) then q else 0) =
      ofBits (toBits (d + 1) (wordVal w 0 + wordVal w 1))
    rw [ofBits_toBits hS, ← h3]
    by_cases hqS : q ≤ wordVal w 0 + wordVal w 1
    · simp only [hqS, decide_true, ite_true]
      rw [Nat.mod_eq_sub_mod hqS, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hqS, decide_false]
      rw [Nat.mod_eq_of_lt (by omega)]
      simp

/-- Modular addition (Lemma 8). -/
theorem add_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ q d : ℕ, 2 ≤ q → q < 2 ^ d →
      HasParsimoniousEncoding (addLang q d) (C * (d + 1)) (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := ltConst_hasParsimoniousEncoding
  obtain ⟨C₂, hC₂⟩ := Words.add_hasParsimoniousEncoding
  set C₀ := max (max C₁ C₂) 5
  have hC₀ : 5 ≤ C₀ := le_max_right _ _
  have hC₁₀ : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂₀ : C₂ ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨6 + 54 * C₀, fun q d hq hqd ↦ ?_⟩
  have hr := one_le_add_one_rpow d
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hδ : ∀ c ≤ 6 + 54 * C₀, c ≤ (6 + 54 * C₀) * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) :=
    fun c hc ↦ hc.trans (le_mul_of_one_le_right (by linarith) hr)
  have hs : ∀ c ≤ C₀, c * ((d : ℝ) + 1) ≤ C₀ * (d + 1) :=
    fun c hc ↦ mul_le_mul_of_nonneg_right hc (by linarith)
  have henc : ∀ k, HasParsimoniousEncoding (addGadgets q d k).L (C₀ * (d + 1))
      ((6 + 54 * C₀) * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
    intro k
    fin_cases k
    · exact (hC₁ q d hqd).mono (hs _ hC₁₀) (hδ _ (by linarith))
    · exact (hC₁ q d hqd).mono (hs _ hC₁₀) (hδ _ (by linarith))
    · exact (hC₁ q d hqd).mono (hs _ hC₁₀) (hδ _ (by linarith))
    · exact (hC₂ d).mono (hs _ hC₂₀) (hδ _ (by linarith))
    · exact (hC₂ d).mono (hs _ hC₂₀) (hδ _ (by linarith))
    · exact (scale_hasParsimoniousEncoding q d).mono (hs _ hC₀) (hδ _ (by linarith))
  have h := Gadget.hasParsimoniousEncoding_lang Function.Embedding.inl (addGadgets q d) henc
    (hδ 3 (by linarith)) fun x x' hx hx' hxx' ↦ by
      obtain ⟨-, -, -, h3, h4, h5⟩ := (holds_addGadgets hqd).1 hx
      obtain ⟨-, -, -, h3', h4', h5'⟩ := (holds_addGadgets hqd).1 hx'
      have hw : ∀ p, x (.inl p) = x' (.inl p) := congrFun hxx'
      simp only [hw] at h3 h4
      -- The sum, then `β`, then `β q` are determined.
      have hS := ofBits_injective (h3.symm.trans h3')
      have h4'' := h4.trans ((congrArg ofBits hS).trans h4'.symm)
      have key : (if x (.inr (.inr (.inl ()))) then q else 0) =
          (if x' (.inr (.inr (.inl ()))) then q else 0) := by omega
      have hβ : x (.inr (.inr (.inl ()))) = x' (.inr (.inr (.inl ()))) := by
        cases hb : x (.inr (.inr (.inl ()))) <;> cases hb' : x' (.inr (.inr (.inl ()))) <;>
          rw [hb, hb'] at key <;> simp at key ⊢ <;> omega
      funext p
      rcases p with p | i | ⟨⟩ | i
      · exact hw p
      · exact congrFun hS i
      · exact hβ
      · rw [h5, h5', hβ]
  rw [lang_addGadgets hqd] at h
  refine h.mono ?_ le_rfl
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  push_cast
  nlinarith

/-! ### Modular multiplication -/

/-- Zero-padding a word does not change its value. -/
theorem ofBits_pad {d D : ℕ} {z : Fin d → Bool} {v : Fin D → Bool} (hdD : d ≤ D)
    (h : ∀ i : Fin D, v i = if h : i.val < d then z ⟨i, h⟩ else false) : ofBits v = ofBits z := by
  rw [ofBits_eq_sum_range, ofBits_eq_sum_range, sum_subset (range_mono hdD)]
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi := mem_range.1 hi
    simp only [hi, ↓reduceDIte, h]
    split_ifs <;> simp
  · intro i _ hi
    have : ¬ i < d := by simpa using hi
    simp [this]

/-- The bits of `θ q = Q`, for a `d`-bit `θ`, a `2d`-bit `Q` and a public `q`. -/
def mulConstLang (q d : ℕ) : Set (Fin d ⊕ Fin (2 * d) → Bool) :=
  {v | ofBits (fun i ↦ v (.inl i)) * q = ofBits (fun i ↦ v (.inr i))}

/-- Moving the second factor of `ECDLog.mulLang` to the end. -/
def mulConstEquiv (d : ℕ) : (Fin d ⊕ Fin d ⊕ Fin (2 * d)) ≃ ((Fin d ⊕ Fin (2 * d)) ⊕ Fin d) where
  toFun := Sum.elim (fun i ↦ .inl (.inl i)) (Sum.elim (fun i ↦ .inr i) fun i ↦ .inl (.inr i))
  invFun := Sum.elim (Sum.elim (fun i ↦ .inl i) fun i ↦ .inr (.inr i)) fun i ↦ .inr (.inl i)
  left_inv := by rintro (i | i | i) <;> rfl
  right_inv := by rintro ((i | i) | i) <;> rfl

theorem mulConst_hasParsimoniousEncoding {q d : ℕ} (hd : 1 ≤ d) (hqd : q < 2 ^ d) :
    HasParsimoniousEncoding (mulConstLang q d) (550 * (d + 1))
      (136 * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  have h := ((ECDLog.mulLang_hasParsimoniousEncoding hd).comap
    (mulConstEquiv d).symm).langSection (toBits d q)
  have heq : langSection {w | w ∘ (mulConstEquiv d).symm.symm ∈ ECDLog.mulLang d} (toBits d q) =
      mulConstLang q d := by
    ext v
    simp [langSection, mulConstLang, ECDLog.mulLang, mulConstEquiv, ofBits_toBits hqd]
  rw [heq] at h
  refine h.mono le_rfl (max_le le_rfl ?_)
  have := one_le_add_one_rpow d
  linarith

/-- The global positions of the modular multiplier: the words `x, y, z`, the quotient `θ`, the
products `P = x y` and `Q = θ q`, and zero bits for padding `z` and the top bit of `Q + z`. -/
abbrev MulPos (d : ℕ) : Type :=
  (Fin 3 × Fin d) ⊕ Fin d ⊕ Fin (2 * d) ⊕ Fin (2 * d) ⊕ Fin (d + 1)

/-- The gadgets of the modular multiplier: `x, y, z < q`, `x y = P`, `θ q = Q`, `Q + z = P`, and
the zero bits. -/
def mulGadgets (q d : ℕ) : Fin 7 → Gadget (MulPos d) :=
  ![{ I := Fin d, φ := fun i ↦ .inl (0, i), L := ltConstLang q d },
    { I := Fin d, φ := fun i ↦ .inl (1, i), L := ltConstLang q d },
    { I := Fin d, φ := fun i ↦ .inl (2, i), L := ltConstLang q d },
    { I := Fin d ⊕ Fin d ⊕ Fin (2 * d),
      φ := Sum.elim (fun i ↦ .inl (0, i))
        (Sum.elim (fun i ↦ .inl (1, i)) fun i ↦ .inr (.inr (.inl i))),
      L := ECDLog.mulLang d },
    { I := Fin d ⊕ Fin (2 * d),
      φ := Sum.elim (fun i ↦ .inr (.inl i)) fun i ↦ .inr (.inr (.inr (.inl i))),
      L := mulConstLang q d },
    { I := Fin (2 * d) ⊕ Fin (2 * d) ⊕ Fin (2 * d + 1),
      φ := Sum.elim (fun i ↦ .inr (.inr (.inr (.inl i))))
        (Sum.elim (fun i ↦ if h : i.val < d then .inl (2, ⟨i, h⟩)
            else .inr (.inr (.inr (.inr ⟨i - d, by omega⟩))))
          fun i ↦ if h : i.val < 2 * d then .inr (.inr (.inl ⟨i, h⟩))
            else .inr (.inr (.inr (.inr ⟨d, by omega⟩)))),
      L := Words.addLang (2 * d) },
    { I := Fin (d + 1), φ := fun i ↦ .inr (.inr (.inr (.inr i))), L := Words.zeroLang (d + 1) }]

section

variable {d : ℕ} (x : MulPos d → Bool)

/-- The value of word `j` of `x, y, z`. -/
abbrev mx (j : Fin 3) : ℕ := ofBits fun i ↦ x (.inl (j, i))
/-- The value of `θ`. -/
abbrev mθ : ℕ := ofBits fun i ↦ x (.inr (.inl i))
/-- The value of `P`. -/
abbrev mP : ℕ := ofBits fun i ↦ x (.inr (.inr (.inl i)))
/-- The value of `Q`. -/
abbrev mQ : ℕ := ofBits fun i ↦ x (.inr (.inr (.inr (.inl i))))

end

theorem holds_mulGadgets {q d : ℕ} {x : MulPos d → Bool} :
    (∀ k, (mulGadgets q d k).Holds x) ↔
      mx x 0 < q ∧ mx x 1 < q ∧ mx x 2 < q ∧ mx x 0 * mx x 1 = mP x ∧ mθ x * q = mQ x ∧
        mQ x + mx x 2 = mP x ∧ ∀ i, x (.inr (.inr (.inr (.inr i)))) = false := by
  -- Under the zero bits, the adder reads `Q + z = P`.
  have hadd (h0 : ∀ i, x (.inr (.inr (.inr (.inr i)))) = false) :
      (mulGadgets q d 5).Holds x ↔ mQ x + mx x 2 = mP x := by
    have hz : (ofBits fun i : Fin (2 * d) ↦ x (if h : i.val < d then .inl (2, ⟨i, h⟩)
        else .inr (.inr (.inr (.inr ⟨i - d, by omega⟩))))) = mx x 2 :=
      ofBits_pad (by omega) fun i ↦ by split_ifs <;> simp [h0]
    have hP : (ofBits fun i : Fin (2 * d + 1) ↦ x (if h : i.val < 2 * d then
        .inr (.inr (.inl ⟨i, h⟩)) else .inr (.inr (.inr (.inr ⟨d, by omega⟩))))) = mP x :=
      ofBits_pad (by omega) fun i ↦ by split_ifs <;> simp [h0]
    change (ofBits fun i : Fin (2 * d) ↦ x (.inr (.inr (.inr (.inl i))))) +
        (ofBits fun i : Fin (2 * d) ↦ x (if h : i.val < d then .inl (2, ⟨i, h⟩)
          else .inr (.inr (.inr (.inr ⟨i - d, by omega⟩))))) =
        (ofBits fun i : Fin (2 * d + 1) ↦ x (if h : i.val < 2 * d then
          .inr (.inr (.inl ⟨i, h⟩)) else .inr (.inr (.inr (.inr ⟨d, by omega⟩))))) ↔ _
    rw [hz, hP]
  constructor
  · intro h
    have h6 : ∀ i, x (.inr (.inr (.inr (.inr i)))) = false :=
      Words.ofBits_eq_zero_iff.1 (h 6)
    exact ⟨h 0, h 1, h 2, h 3, h 4, (hadd h6).1 (h 5), h6⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact (hadd h6).2 h5
    · exact Words.ofBits_eq_zero_iff.2 h6

theorem lang_mulGadgets {q d : ℕ} (hq : 2 ≤ q) (hqd : q < 2 ^ d) :
    Gadget.lang Function.Embedding.inl (mulGadgets q d) = mulLang q d := by
  ext w
  constructor
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := holds_mulGadgets.1 hx
    refine ⟨h0, h1, h2, ?_⟩
    change mx x 0 * mx x 1 % q = mx x 2
    rw [h3, ← h5, ← h4, mul_comm (mθ x) q, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  · rintro ⟨h0, h1, h2, h3⟩
    -- Guess `θ = ⌊x y / q⌋`, `P = x y` and `Q = θ q`.
    have hxy : wordVal w 0 * wordVal w 1 < 2 ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul'' (h0.trans hqd) (h1.trans hqd)
    have hθ : wordVal w 0 * wordVal w 1 / q < 2 ^ d := by
      refine lt_of_lt_of_le ?_ hqd.le
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact Nat.mul_lt_mul'' h0 h1
    have hQ : wordVal w 0 * wordVal w 1 / q * q < 2 ^ (2 * d) :=
      (Nat.div_mul_le_self _ _).trans_lt hxy
    refine ⟨Sum.elim w (Sum.elim (toBits d (wordVal w 0 * wordVal w 1 / q))
      (Sum.elim (toBits (2 * d) (wordVal w 0 * wordVal w 1))
        (Sum.elim (toBits (2 * d) (wordVal w 0 * wordVal w 1 / q * q)) fun _ ↦ false))), rfl,
      holds_mulGadgets.2 ⟨h0, h1, h2, ?_, ?_, ?_, fun _ ↦ rfl⟩⟩
    · exact (ofBits_toBits hxy).symm
    · change ofBits (toBits d _) * q = ofBits (toBits (2 * d) _)
      rw [ofBits_toBits hθ, ofBits_toBits hQ]
    · change ofBits (toBits (2 * d) _) + wordVal w 2 = ofBits (toBits (2 * d) _)
      rw [ofBits_toBits hQ, ofBits_toBits hxy, ← h3]
      exact Nat.div_add_mod' _ _

/-- Modular multiplication (Lemma 8). -/
theorem mul_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ q d : ℕ, 2 ≤ q → q < 2 ^ d →
      HasParsimoniousEncoding (mulLang q d) (C * (d + 1)) (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := ltConst_hasParsimoniousEncoding
  obtain ⟨C₂, hC₂⟩ := Words.add_hasParsimoniousEncoding
  obtain ⟨C₃, hC₃⟩ := Words.zero_hasParsimoniousEncoding
  set C₀ := max (max C₁ (2 * C₂)) (max (2 * C₃) 550)
  have hC₀ : 550 ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₁₀ : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂₀ : 2 * C₂ ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃₀ : 2 * C₃ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨10 + 63 * C₀, fun q d hq hqd ↦ ?_⟩
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hqd; omega
    · exact h
  have hr := one_le_add_one_rpow d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hδ : ∀ c ≤ 10 + 63 * C₀, c ≤ (10 + 63 * C₀) * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) :=
    fun c hc ↦ hc.trans (le_mul_of_one_le_right (by linarith) hr)
  have hs : ∀ c ≤ C₀, c * ((d : ℝ) + 1) ≤ C₀ * (d + 1) :=
    fun c hc ↦ mul_le_mul_of_nonneg_right hc (by linarith)
  have h136 : 136 * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ (10 + 63 * C₀) * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have henc : ∀ k, HasParsimoniousEncoding (mulGadgets q d k).L (C₀ * (d + 1))
      ((10 + 63 * C₀) * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
    intro k
    fin_cases k
    · exact (hC₁ q d hqd).mono (hs _ hC₁₀) (hδ _ (by linarith))
    · exact (hC₁ q d hqd).mono (hs _ hC₁₀) (hδ _ (by linarith))
    · exact (hC₁ q d hqd).mono (hs _ hC₁₀) (hδ _ (by linarith))
    · exact (ECDLog.mulLang_hasParsimoniousEncoding hd1).mono (hs _ hC₀) h136
    · exact (mulConst_hasParsimoniousEncoding hd1 hqd).mono (hs _ hC₀) h136
    · refine (hC₂ (2 * d)).mono ?_ (hδ _ (by linarith))
      push_cast
      nlinarith
    · refine (hC₃ (d + 1)).mono ?_ (hδ _ (by linarith))
      push_cast
      nlinarith
  have h := Gadget.hasParsimoniousEncoding_lang Function.Embedding.inl (mulGadgets q d) henc
    (hδ 3 (by linarith)) fun x x' hx hx' hxx' ↦ by
      obtain ⟨-, -, -, h3, h4, h5, h6⟩ := holds_mulGadgets.1 hx
      obtain ⟨-, -, -, h3', h4', h5', h6'⟩ := holds_mulGadgets.1 hx'
      have hw : ∀ p, x (.inl p) = x' (.inl p) := congrFun hxx'
      simp only [mx, hw] at h3 h5
      simp only [mx] at h3' h5'
      -- `P`, then `Q`, then `θ` are determined.
      have hP := ofBits_injective (h3.symm.trans h3')
      have hQv : mQ x = mQ x' := by
        have := h5.trans ((congrArg ofBits hP).trans h5'.symm)
        omega
      have hQ := ofBits_injective hQv
      have hθ : (fun i ↦ x (.inr (.inl i))) = fun i ↦ x' (.inr (.inl i)) :=
        ofBits_injective (Nat.eq_of_mul_eq_mul_right (by omega) (h4.trans (hQv.trans h4'.symm)))
      funext p
      rcases p with p | i | i | i | i
      · exact hw p
      · exact congrFun hθ i
      · exact congrFun hP i
      · exact congrFun hQ i
      · rw [h6, h6']
  rw [lang_mulGadgets hq hqd] at h
  refine h.mono ?_ le_rfl
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  push_cast
  nlinarith

end ModArith

/-- A constraint on variables indexed by `V`: `x_i + x_j ≡ x_k`, `x_i x_j ≡ x_k` or
`x_i ≡ c`. -/
inductive ModConstraint (V : Type) where
  /-- `x_i + x_j ≡ x_k`. -/
  | add (i j k : V)
  /-- `x_i x_j ≡ x_k`. -/
  | mul (i j k : V)
  /-- `x_i ≡ c` for a public constant `c`. -/
  | const (i : V) (c : ℕ)

namespace ModConstraint

variable {V : Type}

/-- The constraint holds modulo `q` for the values `x`. -/
def Holds (q : ℕ) (x : V → ℕ) : ModConstraint V → Prop
  | add i j k => (x i + x j) % q = x k % q
  | mul i j k => x i * x j % q = x k % q
  | const i c => x i % q = c % q

/-- The language of Corollary 1: canonical words `w ∈ (ℤ/q)^{n_w}` for which
some canonical `u ∈ (ℤ/q)^{n_u}` makes `(w, u)` satisfy all constraints in `cs`. -/
def lang (q d n_w n_u : ℕ) (cs : List (ModConstraint (Fin (n_w + n_u)))) :
    Set (Fin n_w × Fin d → Bool) :=
  {w | (∀ j, wordVal w j < q) ∧
    ∃ u : Fin n_u → ℕ, (∀ j, u j < q) ∧ ∀ c ∈ cs, c.Holds q (Fin.append (wordVal w) u)}

/-- The gadget of a constraint, on the words of the variables. -/
def gadget (q d : ℕ) : ModConstraint V → Gadget (V × Fin d)
  | add i j k =>
    { I := Fin 3 × Fin d, φ := fun p ↦ (![i, j, k] p.1, p.2), L := ModArith.addLang q d }
  | mul i j k =>
    { I := Fin 3 × Fin d, φ := fun p ↦ (![i, j, k] p.1, p.2), L := ModArith.mulLang q d }
  | const i c => { I := Fin d, φ := fun b ↦ (i, b), L := {toBits d (c % q)} }

/-- The gadgets of a constraint system: one per constraint, and a range check per variable. -/
def gadgets (q d : ℕ) (cs : List (ModConstraint V)) :
    Fin cs.length ⊕ V → Gadget (V × Fin d) :=
  Sum.elim (fun c ↦ (cs.get c).gadget q d)
    fun j ↦ { I := Fin d, φ := fun b ↦ (j, b), L := ltConstLang q d }

theorem holds_gadget {q d : ℕ} (hqd : q < 2 ^ d) {x : V × Fin d → Bool}
    (hx : ∀ j, wordVal x j < q) (c : ModConstraint V) :
    (c.gadget q d).Holds x ↔ c.Holds q (wordVal x) := by
  cases c with
  | add i j k =>
    change wordVal (x ∘ _) 0 < q ∧ wordVal (x ∘ _) 1 < q ∧ wordVal (x ∘ _) 2 < q ∧
      (wordVal (x ∘ _) 0 + wordVal (x ∘ _) 1) % q = wordVal (x ∘ _) 2 ↔ _
    change wordVal x i < q ∧ wordVal x j < q ∧ wordVal x k < q ∧
      (wordVal x i + wordVal x j) % q = wordVal x k ↔
        (wordVal x i + wordVal x j) % q = wordVal x k % q
    rw [Nat.mod_eq_of_lt (hx k)]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx i, hx j, hx k, h⟩⟩
  | mul i j k =>
    change wordVal x i < q ∧ wordVal x j < q ∧ wordVal x k < q ∧
      (wordVal x i * wordVal x j) % q = wordVal x k ↔
        wordVal x i * wordVal x j % q = wordVal x k % q
    rw [Nat.mod_eq_of_lt (hx k)]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx i, hx j, hx k, h⟩⟩
  | const i c =>
    change x ∘ (fun b ↦ (i, b)) = toBits d (c % q) ↔ wordVal x i % q = c % q
    rw [Nat.mod_eq_of_lt (hx i)]
    constructor
    · intro h
      rw [wordVal, show (fun b ↦ x (i, b)) = toBits d (c % q) from h,
        ofBits_toBits ((Nat.mod_lt _ (by have := hx i; omega)).trans hqd)]
    · intro h
      rw [← h, wordVal, toBits_ofBits]
      rfl

/-- The interface: the first `n_w` variables. -/
def iface (d n_w n_u : ℕ) : Fin n_w × Fin d ↪ Fin (n_w + n_u) × Fin d :=
  (Fin.castAddEmb n_u).prodMap (Function.Embedding.refl _)

theorem append_wordVal {d n_w n_u : ℕ} (x : Fin (n_w + n_u) × Fin d → Bool) :
    Fin.append (wordVal (x ∘ iface d n_w n_u)) (fun j ↦ wordVal x (Fin.natAdd n_w j)) =
      wordVal x := by
  funext j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]

theorem lang_eq {q d n_w n_u : ℕ} (hqd : q < 2 ^ d) (cs : List (ModConstraint (Fin (n_w + n_u)))) :
    lang q d n_w n_u cs = Gadget.lang (iface d n_w n_u) (gadgets q d cs) := by
  ext w
  constructor
  · rintro ⟨hw, u, hu, hcs⟩
    set v := Fin.append (wordVal w) u
    have hv : ∀ j, v j < q := fun j ↦
      Fin.addCases (fun j ↦ by simp [v, hw j]) (fun j ↦ by simp [v, hu j]) j
    have hval : wordVal (fun p ↦ toBits d (v p.1) p.2) = v :=
      funext fun j ↦ ofBits_toBits ((hv j).trans hqd)
    refine ⟨fun p ↦ toBits d (v p.1) p.2, ?_, ?_⟩
    · funext ⟨j, b⟩
      change toBits d (v (Fin.castAdd n_u j)) b = w (j, b)
      rw [show v (Fin.castAdd n_u j) = wordVal w j from Fin.append_left _ _ _, wordVal,
        toBits_ofBits]
    · rintro (c | j)
      · refine (holds_gadget hqd (fun j ↦ by rw [hval]; exact hv j) _).2 ?_
        rw [hval]
        exact hcs _ (List.mem_iff_get.2 ⟨c, rfl⟩)
      · change wordVal (fun p ↦ toBits d (v p.1) p.2) j < q
        rw [hval]
        exact hv j
  · rintro ⟨x, rfl, hx⟩
    have hcan : ∀ j, wordVal x j < q := fun j ↦ hx (.inr j)
    refine ⟨fun j ↦ hcan _, fun j ↦ wordVal x (Fin.natAdd n_w j), fun j ↦ hcan _, ?_⟩
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    rw [append_wordVal]
    exact (holds_gadget hqd hcan _).1 (hx (.inl i))

/-- The encodings of the gadgets of a constraint system. -/
theorem gadgets_hasParsimoniousEncoding :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ (q d : ℕ) {V : Type} (cs : List (ModConstraint V)), 2 ≤ q →
      q < 2 ^ d →
      ∀ k, HasParsimoniousEncoding (gadgets q d cs k).L (C * (d + 1))
        (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := ltConst_hasParsimoniousEncoding
  obtain ⟨Ca, hCa⟩ := ModArith.add_hasParsimoniousEncoding
  obtain ⟨Cm, hCm⟩ := ModArith.mul_hasParsimoniousEncoding
  set C₀ := max (max Ca Cm) (max C₁ 3)
  have h3 : 3 ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₁ₒ : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCa₀ : Ca ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hCm₀ : Cm ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₀, h3, fun q d V cs hq hqd k ↦ ?_⟩
  have hr := one_le_add_one_rpow d
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hδ : ∀ c ≤ C₀, c ≤ C₀ * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) :=
    fun c hc ↦ hc.trans (le_mul_of_one_le_right (by linarith) hr)
  have hs : ∀ c ≤ C₀, c * ((d : ℝ) + 1) ≤ C₀ * (d + 1) :=
    fun c hc ↦ mul_le_mul_of_nonneg_right hc (by linarith)
  have hr' : ∀ c ≤ C₀, c * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ C₀ * ((d : ℝ) + 1) ^ (3 / 4 : ℝ) :=
    fun c hc ↦ mul_le_mul_of_nonneg_right hc (by positivity)
  rcases k with c | j
  · cases h : cs.get c with
    | add i j k =>
      rw [gadgets, Sum.elim_inl, h]
      exact (hCa q d hq hqd).mono (hs _ hCa₀) (hr' _ hCa₀)
    | mul i j k =>
      rw [gadgets, Sum.elim_inl, h]
      exact (hCm q d hq hqd).mono (hs _ hCm₀) (hr' _ hCm₀)
    | const i c =>
      rw [gadgets, Sum.elim_inl, h]
      change HasParsimoniousEncoding ({toBits d (c % q)} : Set (Fin d → Bool)) _ _
      refine (hasParsimoniousEncoding_const _).mono ?_ (hδ _ h3)
      rw [Fintype.card_fin]
      calc (3 * (d : ℝ)) ≤ 3 * (d + 1) := by linarith
        _ ≤ C₀ * (d + 1) := hs _ h3
  · exact (hC₁ q d hqd).mono (hs _ hC₁ₒ) (hδ _ hC₁ₒ)

theorem holds_gadgets {q d : ℕ} (hqd : q < 2 ^ d) {cs : List (ModConstraint V)}
    {x : V × Fin d → Bool} :
    (∀ k, (gadgets q d cs k).Holds x) ↔
      (∀ j, wordVal x j < q) ∧ ∀ c ∈ cs, c.Holds q (wordVal x) := by
  constructor
  · intro hx
    have hcan : ∀ j, wordVal x j < q := fun j ↦ hx (.inr j)
    refine ⟨hcan, fun c hc ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact (holds_gadget hqd hcan _).1 (hx (.inl i))
  · rintro ⟨hcan, hcs⟩ (c | j)
    · exact (holds_gadget hqd hcan _).2 (hcs _ (List.mem_iff_get.2 ⟨c, rfl⟩))
    · exact hcan j

theorem card_bound {C : ℝ} (hC : 3 ≤ C) (d : ℕ) (V : Type) [Fintype V] (n_c : ℕ) :
    (Fintype.card (V × Fin d) : ℝ) + 9 * ∑ _k : Fin n_c ⊕ V, C * ((d : ℝ) + 1) ≤
      (1 + 9 * C) * (n_c + Fintype.card V + 1) * (d + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin, sum_const, card_univ, Fintype.card_sum,
    nsmul_eq_mul]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ n_c := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg h1 hd) (by linarith : (0 : ℝ) ≤ C),
    mul_nonneg (mul_nonneg h4 hd) (by linarith : (0 : ℝ) ≤ C)]

/-- Constraint systems over any finite set of variables, with any interface wiring. -/
theorem hasEncoding_gadgets :
    ∃ C : ℝ, ∀ (q d : ℕ) {V J : Type} [Fintype V] [DecidableEq V]
      (cs : List (ModConstraint V)) (ψ : J ↪ V × Fin d), 2 ≤ q → q < 2 ^ d →
      HasEncoding (Gadget.lang ψ (gadgets q d cs))
        (C * (cs.length + Fintype.card V + 1) * (d + 1)) (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := gadgets_hasParsimoniousEncoding
  refine ⟨1 + 9 * C, fun q d V J _ _ cs ψ hq hqd ↦ ?_⟩
  have hr := one_le_add_one_rpow d
  exact (Gadget.hasEncoding_lang _ _ (fun k ↦ (h q d cs hq hqd k).hasEncoding)
    (by nlinarith)).mono (card_bound hC d V _)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Constraint systems over any finite set of variables, parsimonious case. -/
theorem hasParsimoniousEncoding_gadgets :
    ∃ C : ℝ, ∀ (q d : ℕ) {V J : Type} [Fintype V] [DecidableEq V]
      (cs : List (ModConstraint V)) (ψ : J ↪ V × Fin d), 2 ≤ q → q < 2 ^ d →
      (∀ x x' : V × Fin d → Bool, (∀ k, (gadgets q d cs k).Holds x) →
        (∀ k, (gadgets q d cs k).Holds x') → x ∘ ψ = x' ∘ ψ → x = x') →
      HasParsimoniousEncoding (Gadget.lang ψ (gadgets q d cs))
        (C * (cs.length + Fintype.card V + 1) * (d + 1)) (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := gadgets_hasParsimoniousEncoding
  refine ⟨1 + 9 * C, fun q d V J _ _ cs ψ hq hqd hdet ↦ ?_⟩
  have hr := one_le_add_one_rpow d
  exact (Gadget.hasParsimoniousEncoding_lang _ _ (h q d cs hq hqd) (by nlinarith) hdet).mono
    (card_bound hC d V _) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **Corollary 1** (Arithmetic circuit satisfiability): a constraint system with `n_c` constraints
and `n_u` auxiliary variables has an encoding with `O((n_c + n_u + n_w) d)` edges and degree
`O(d^{3/4})`. -/
theorem lang_hasEncoding :
    ∃ C : ℝ, ∀ (q d n_w n_u : ℕ) (cs : List (ModConstraint (Fin (n_w + n_u)))), 2 ≤ q →
      q < 2 ^ d →
      HasEncoding (lang q d n_w n_u cs) (C * (cs.length + n_u + n_w + 1) * (d + 1))
        (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, h⟩ := hasEncoding_gadgets
  refine ⟨C, fun q d n_w n_u cs hq hqd ↦ ?_⟩
  rw [lang_eq hqd]
  refine (h q d cs (iface d n_w n_u) hq hqd).mono (le_of_eq ?_) le_rfl
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- **Corollary 1** (Arithmetic circuit satisfiability), parsimonious case: if the auxiliary values
are unique, the encoding is parsimonious. -/
theorem lang_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ (q d n_w n_u : ℕ) (cs : List (ModConstraint (Fin (n_w + n_u)))), 2 ≤ q →
      q < 2 ^ d →
      (∀ w ∈ lang q d n_w n_u cs, ∀ u u' : Fin n_u → ℕ, (∀ j, u j < q) → (∀ j, u' j < q) →
        (∀ c ∈ cs, c.Holds q (Fin.append (wordVal w) u)) →
        (∀ c ∈ cs, c.Holds q (Fin.append (wordVal w) u')) → u = u') →
      HasParsimoniousEncoding (lang q d n_w n_u cs) (C * (cs.length + n_u + n_w + 1) * (d + 1))
        (C * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, h⟩ := hasParsimoniousEncoding_gadgets
  refine ⟨C, fun q d n_w n_u cs hq hqd huniq ↦ ?_⟩
  rw [lang_eq hqd]
  refine (h q d cs (iface d n_w n_u) hq hqd fun x x' hx hx' hxx' ↦ ?_).mono
    (le_of_eq (by simp only [Fintype.card_fin]; push_cast; ring)) le_rfl
  -- The auxiliary values agree, hence so do all words.
  obtain ⟨hcan, hcs⟩ := (holds_gadgets hqd).1 hx
  obtain ⟨hcan', hcs'⟩ := (holds_gadgets hqd).1 hx'
  have hmem : x ∘ iface d n_w n_u ∈ lang q d n_w n_u cs := by
    rw [lang_eq hqd]
    exact ⟨x, rfl, hx⟩
  have hu := huniq _ hmem (fun j ↦ wordVal x (Fin.natAdd n_w j))
    (fun j ↦ wordVal x' (Fin.natAdd n_w j)) (fun j ↦ hcan _) (fun j ↦ hcan' _)
    (by rw [append_wordVal]; exact hcs) (by rw [hxx', append_wordVal]; exact hcs')
  have hv : wordVal x = wordVal x' := by
    rw [← append_wordVal x, ← append_wordVal x', hxx', hu]
  funext ⟨j, b⟩
  have := congrFun (toBits_ofBits fun b ↦ x (j, b)) b
  have h' := congrFun (toBits_ofBits fun b ↦ x' (j, b)) b
  rw [← this, ← h']
  exact congrArg (fun v ↦ toBits d v b) (congrFun hv j)

end ModConstraint

end ECDLog

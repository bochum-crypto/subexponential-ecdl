import ECDLog.BTN.Encoding
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Groups, factor bases and decomposition oracles

The objects the master theorem is about: the group-operation language of a group represented by
bit words (Definition 4), the hashed factor bases of a seed (Definition
8) and their sizes (Lemma 9), and the
specification of a decomposition oracle.

## Main definitions

* `ECDLog.Master.groupOpLang`: the bit words of the triples `(A, B, A + B)`.
* `ECDLog.hash`: the hash `H(z) = (α z + β) mod s`, as a natural number below `s`.
* `ECDLog.Master.Seed`, `ECDLog.Master.factorBase`: seeds and the factor base of a seed.
* `ECDLog.Master.decompSet`, `ECDLog.Master.DecompOracle`: decompositions of a target and the
  specification of an oracle that finds one.

## Main results

Lemma 9:
* `ECDLog.card_hash_lt`: `Pr[H(z) < τ] = τ / s`.
* `ECDLog.card_hash_lt_pair`: `Pr[H(z) < τ ∧ H(z') < τ] = τ (τ - 1) / (s (s - 1))` for
  `z ≠ z'`.
* `ECDLog.Master.sum_factorBaseSize`: the factor bases of a seed have `m |G| τ / h` elements on
  average.
-/

/-!
## Hashed factor bases

Definition 8 of the paper: a seed `σ = (α, β) ∈ 𝔽_h^* × 𝔽_h` hashes
`z ∈ 𝔽_h` to `H(z) = (α z + β) mod h`, and the factor base of `σ` is the set of group elements
whose bits, read as an integer, hash below a threshold `τ`. Probabilities over a uniform seed are
stated as counts of seeds.
-/

namespace ECDLog

/-- The hash `H(z) = (α z + β) mod s` of the seed `σ = (α, β)`, as a natural number. -/
def hash {s : ℕ} (σ : (ZMod s)ˣ × ZMod s) (z : ZMod s) : ℕ :=
  ((σ.1 : ZMod s) * z + σ.2).val

/-- The elements whose represented bits hash below `τ`. -/
def Master.factorBase {G : Type*} {ℓ h : ℕ} (rep : G → Fin ℓ → Bool)
    (σ : (ZMod h)ˣ × ZMod h) (τ : ℕ) : Set G :=
  {A | hash σ (ofBits (rep A) : ZMod h) < τ}

open Finset

variable {s : ℕ}

/-- Exactly `τ` residues have canonical representative below `τ ≤ s`. -/
theorem card_val_lt [NeZero s] {τ : ℕ} (hτ : τ ≤ s) :
    (univ.filter fun y : ZMod s ↦ y.val < τ).card = τ := by
  rw [← card_range τ]
  refine card_bij' (fun y _ ↦ y.val) (fun n _ ↦ (n : ZMod s)) ?_ ?_ ?_ ?_
  · intro y hy
    simpa using hy
  · intro n hn
    simp only [mem_range] at hn
    simpa [ZMod.val_natCast_of_lt (hn.trans_le hτ)] using hn
  · intro y _
    simp
  · intro n hn
    simp only [mem_range] at hn
    exact ZMod.val_natCast_of_lt (hn.trans_le hτ)

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (p : α × β → Prop)
    [DecidablePred p] :
    (univ.filter p).card = ∑ a, (univ.filter fun b ↦ p (a, b)).card := by
  simp only [card_filter]
  exact Fintype.sum_prod_type _

/-- Lemma 9: for every `z`, exactly `(s - 1) τ` of
the `(s - 1) s` seeds hash `z` below `τ`. -/
theorem card_hash_lt [Fact s.Prime] (z : ZMod s) {τ : ℕ} (hτ : τ ≤ s) :
    (Finset.univ.filter fun σ : (ZMod s)ˣ × ZMod s ↦ hash σ z < τ).card = (s - 1) * τ := by
  -- For fixed `α`, `β ↦ α z + β` is a bijection of `ZMod s`.
  have hα (α : (ZMod s)ˣ) :
      (univ.filter fun β : ZMod s ↦ hash (α, β) z < τ).card = τ := by
    refine (card_equiv (Equiv.addLeft ((α : ZMod s) * z)) ?_).trans (card_val_lt hτ)
    intro β
    rw [mem_filter, mem_filter]
    simp [hash]
  rw [card_filter_prod]
  simp only [hα, sum_const, card_univ, ZMod.card_units, smul_eq_mul]

/-- Lemma 9, pairs: for `z ≠ z'`, exactly `τ (τ - 1)` seeds
hash both below `τ`. -/
theorem card_hash_lt_pair [Fact s.Prime] {z z' : ZMod s} (hz : z ≠ z') {τ : ℕ} (hτ : τ ≤ s) :
    (Finset.univ.filter fun σ : (ZMod s)ˣ × ZMod s ↦ hash σ z < τ ∧ hash σ z' < τ).card =
      τ * (τ - 1) := by
  -- `(α, β) ↦ (H(z), H(z'))` is a bijection onto the pairs of distinct residues.
  have hz' : (z - z' : ZMod s) ≠ 0 := sub_ne_zero.2 hz
  set A := univ.filter fun y : ZMod s ↦ y.val < τ
  rw [show τ * (τ - 1) = A.offDiag.card by rw [offDiag_card, card_val_lt hτ, Nat.mul_sub_one]]
  refine card_bij' (fun σ _ ↦ ((σ.1 : ZMod s) * z + σ.2, (σ.1 : ZMod s) * z' + σ.2))
    (fun t ht ↦ (Units.mk0 ((t.1 - t.2) / (z - z')) (div_ne_zero (sub_ne_zero.2
      (mem_offDiag.1 ht).2.2) hz'), t.1 - (t.1 - t.2) / (z - z') * z)) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    simp only [hash] at hσ
    simp only [mem_offDiag, A, mem_filter, mem_univ, true_and, ne_eq, add_left_inj]
    exact ⟨hσ.1, hσ.2, fun h ↦ hz (σ.1.isUnit.mul_left_cancel h)⟩
  · intro t ht
    obtain ⟨h₁, h₂, -⟩ := mem_offDiag.1 ht
    simp only [A, mem_filter, mem_univ, true_and] at h₁ h₂
    simp only [mem_filter, mem_univ, true_and]
    simp only [hash, Units.val_mk0]
    constructor
    · convert h₁ using 2
      ring
    · convert h₂ using 2
      field_simp
      ring
  · intro σ _
    ext
    · simp only [Units.val_mk0]
      field_simp
      ring
    · simp only
      field_simp
      ring
  · intro t _
    ext
    · simp only [Units.val_mk0]
      ring
    · simp only [Units.val_mk0]
      field_simp
      ring

/-- The hash of a seed is injective. -/
theorem hash_injective [NeZero s] (σ : (ZMod s)ˣ × ZMod s) : Function.Injective (hash σ) := by
  intro z z' h
  exact σ.1.isUnit.mul_left_cancel (add_right_cancel (ZMod.val_injective s h))

end ECDLog

/-!
## Decomposition oracles for the master theorem

A decomposition oracle takes a seed and a target and searches for a sum of elements from the
seed's factor bases. The specification is independent of the network and search used to
implement the oracle.
-/

namespace ECDLog.Master

variable {G : Type*} {ℓ m h : ℕ}

/-- The bit words of triples `(A, B, A + B)` (paper's Definition 4). -/
def groupOpLang [Add G] (rep : G → Fin ℓ → Bool) : Set (Fin 3 × Fin ℓ → Bool) :=
  {w | ∃ A B : G, w = fun t ↦ rep (![A, B, A + B] t.1) t.2}

/-- One affine hash seed for each summand. -/
abbrev Seed (m h : ℕ) := Fin m → (ZMod h)ˣ × ZMod h

/-- The decompositions of `R` with one summand from each designated factor base. -/
def decompSet [AddCommMonoid G] (rep : G → Fin ℓ → Bool) (σ : Seed m h) (τ : ℕ) (R : G) :
    Set (Fin m → G) :=
  {A | (∀ i, A i ∈ factorBase rep (σ i) τ) ∧ (∑ i, A i) = R}

/-- A deterministic oracle that finds a decomposition whenever one exists. -/
structure DecompOracle [AddCommMonoid G] (rep : G → Fin ℓ → Bool) (m h τ : ℕ) where
  /-- Return a decomposition of the target for this seed, if one exists. -/
  dec : Seed m h → G → Option (Fin m → G)
  /-- Every returned tuple is a valid decomposition. -/
  sound : ∀ σ R A, dec σ R = some A → A ∈ decompSet rep σ τ R
  /-- Existence of a decomposition rules out a failed search. -/
  complete : ∀ σ R, (decompSet rep σ τ R).Nonempty → dec σ R ≠ none

theorem DecompOracle.dec_eq_none_iff [AddCommMonoid G] {rep : G → Fin ℓ → Bool} {τ : ℕ}
    (O : DecompOracle rep m h τ) (σ : Seed m h) (R : G) :
    O.dec σ R = none ↔ decompSet rep σ τ R = ∅ := by
  constructor
  · intro hnone
    exact Set.not_nonempty_iff_eq_empty.mp fun hexists ↦ O.complete σ R hexists hnone
  · intro hempty
    cases hdec : O.dec σ R with
    | none => rfl
    | some A =>
      have hmem := O.sound σ R A hdec
      rw [hempty] at hmem
      exact hmem.elim

end ECDLog.Master

/-! ## The total size of the seeded factor bases -/

namespace ECDLog.Master

open Finset

variable {G : Type} [Fintype G] {ℓ m h τ : ℕ}

/-- The total number of slot-tagged factor-base elements. -/
noncomputable def factorBaseSize (rep : G → Fin ℓ → Bool) (σ : Seed m h) (τ : ℕ) : ℕ :=
  ∑ i, (factorBase rep (σ i) τ).ncard

/-- The average total factor-base size is `m * |G| * τ / h`, stated without division. -/
theorem sum_factorBaseSize [Fact h.Prime] (rep : G → Fin ℓ → Bool) (hτ : τ ≤ h) :
    h * (∑ σ : Seed m h, factorBaseSize rep σ τ) =
      m * Fintype.card G * τ * Fintype.card (Seed m h) := by
  classical
  have hcount (i : Fin m) (A : G) :
      h * #{σ : Seed m h | A ∈ factorBase rep (σ i) τ} =
        τ * Fintype.card (Seed m h) := by
    let S := (ZMod h)ˣ × ZMod h
    let T := {j : Fin m // j ≠ i} → S
    let e : Seed m h ≃ S × T := Equiv.funSplitAt i S
    have he : #{σ : Seed m h | A ∈ factorBase rep (σ i) τ} =
        #{s : S | A ∈ factorBase rep s τ} * Fintype.card T := by
      rw [card_equiv e (t := univ.filter (fun s : S ↦ A ∈ factorBase rep s τ) ×ˢ (univ : Finset T))]
      · simp
      · intro σ
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    rw [he, Fintype.card_congr e]
    have hsingle : #{s : S | A ∈ factorBase rep s τ} = (h - 1) * τ := by
      calc
        _ = #{s : (ZMod h)ˣ × ZMod h | hash s (ofBits (rep A) : ZMod h) < τ} := by
          congr 1
          ext s
          constructor
          · intro hs
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩
          · intro hs
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩
        _ = _ := card_hash_lt (ofBits (rep A) : ZMod h) hτ
    rw [hsingle, Fintype.card_prod, show Fintype.card S = (h - 1) * h by
      simp [S, Fintype.card_prod, Nat.totient_prime (Fact.out : Nat.Prime h), ZMod.card]]
    ring
  have hpoint (σ : Seed m h) (i : Fin m) :
      (factorBase rep (σ i) τ).ncard = #{A : G | A ∈ factorBase rep (σ i) τ} := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext A
    simp
  calc
    h * (∑ σ : Seed m h, factorBaseSize rep σ τ) =
        ∑ i : Fin m, ∑ A : G, h * #{σ : Seed m h | A ∈ factorBase rep (σ i) τ} := by
      simp_rw [factorBaseSize, hpoint]
      rw [sum_comm]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp_rw [card_filter, mul_sum]
      rw [sum_comm]
    _ = _ := by simp [hcount, mul_assoc]

end ECDLog.Master

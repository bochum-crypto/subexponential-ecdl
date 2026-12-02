import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov's and Chebyshev's inequalities, counted

For a uniform `w ∈ α^T` and a subset `Y ⊆ α` of density `f = |Y| / |α|`, the number of
coordinates of `w` in `Y` has mean `T f`. If `T f ≥ 2K`, the words with fewer than `K`
coordinates in `Y` are at most a `4 / (T f)` fraction (`ECDLog.card_hits_lt_mul_le`).

Markov's inequality in the same form (`ECDLog.card_le_four_mul_filter`) gives the good seeds:
if values in `[0, M]` average at least `2M/5`, at least a quarter of them are at least `M/5`.

The Chebyshev bound is the tail bound behind collecting relations: with targets drawn
uniformly, a budget of `T` targets yields `K` decomposing ones except with probability
`4 / (T f)`.

The proof is Chebyshev's inequality, counted: the second moment of the centred count is
`T |α|^{T-1} Σ_a χ(a)²` (`ECDLog.sum_sum_apply_sq`), the coordinates being independent.
-/

namespace ECDLog

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- **Second moment of a sum over independent coordinates**: for `χ : α → ℝ` of sum zero,
`Σ_{w ∈ α^T} (Σ_j χ(w j))² = T |α|^{T-1} Σ_a χ(a)²`. -/
theorem sum_sum_apply_sq (χ : α → ℝ) (hχ : ∑ a, χ a = 0) (T : ℕ) :
    ∑ w : Fin T → α, (∑ j, χ (w j)) ^ 2 =
      T * (Fintype.card α : ℝ) ^ (T - 1) * ∑ a, χ a ^ 2 := by
  classical
  -- Each product `χ(w j) χ(w k)` is a product over the coordinates, so its sum factorises.
  have hprod : ∀ j k : Fin T, ∑ w : Fin T → α, χ (w j) * χ (w k) =
      ∏ i, ∑ a, (if i = j then χ a else 1) * (if i = k then χ a else 1) := by
    intro j k
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [prod_mul_distrib]
    simp
  calc ∑ w : Fin T → α, (∑ j, χ (w j)) ^ 2
        = ∑ j, ∑ k, ∑ w : Fin T → α, χ (w j) * χ (w k) := by
          simp_rw [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ ↦ sum_comm
    _ = ∑ _j : Fin T, (Fintype.card α : ℝ) ^ (T - 1) * ∑ a, χ a ^ 2 := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_eq_single j]
          · -- the diagonal: the factor at `j` is `Σ χ²`, every other factor is `|α|`
            rw [hprod, ← mul_prod_erase univ _ (mem_univ j)]
            have hrest : ∀ i ∈ univ.erase j,
                (∑ a : α, (if i = j then χ a else 1) * (if i = j then χ a else 1)) =
                  Fintype.card α := by
              intro i hi
              simp [ne_of_mem_erase hi]
            rw [prod_congr rfl hrest, prod_const, card_erase_of_mem (mem_univ _), card_univ,
              Fintype.card_fin]
            simp only [ite_true, ← sq]
            ring
          · -- off the diagonal the factor at `j` is `Σ χ = 0`
            intro k _ hkj
            rw [hprod]
            exact prod_eq_zero (mem_univ j) (by simp [Ne.symm hkj, hχ])
          · simp
    _ = T * (Fintype.card α : ℝ) ^ (T - 1) * ∑ a, χ a ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **Chebyshev's inequality for the hits of a subset**: if `2K |α| ≤ T |Y|`, the words
`w ∈ α^T` with fewer than `K` coordinates in `Y` number at most `4 |α|^{T+1} / (T |Y|)`. -/
theorem card_hits_lt_mul_le (Y : Finset α) {T K : ℕ}
    (hT : 2 * K * Fintype.card α ≤ T * Y.card) :
    ((univ.filter fun w : Fin T → α ↦ (univ.filter fun j ↦ w j ∈ Y).card < K).card : ℝ) *
        (T * Y.card) ≤ 4 * (Fintype.card α : ℝ) ^ (T + 1) := by
  classical
  set n := Fintype.card α with hn_def
  set d := Y.card with hd_def
  set B := univ.filter fun w : Fin T → α ↦ (univ.filter fun j ↦ w j ∈ Y).card < K
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp only [hd, Nat.cast_zero, mul_zero]
    positivity
  rcases Nat.eq_zero_or_pos T with hT0 | hT0
  · simp only [hT0, Nat.cast_zero, zero_mul, mul_zero]
    positivity
  have hn : 0 < n := by
    obtain ⟨a, -⟩ := card_pos.1 hd
    exact Fintype.card_pos_iff.2 ⟨a⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  -- The centred indicator `χ = 1_Y - f` of `Y`, `f = d / n`.
  set f : ℝ := d / n with hf_def
  have hnf : n * f = d := by rw [hf_def]; field_simp
  let χ : α → ℝ := fun a ↦ (if a ∈ Y then 1 else 0) - f
  have hind : ∀ s : Finset α,
      ∑ a ∈ s, (if a ∈ Y then (1 : ℝ) else 0) = (s.filter (· ∈ Y)).card := by
    intro s
    rw [sum_boole]
  have hχ : ∑ a, χ a = 0 := by
    simp only [χ, sum_sub_distrib, hind, sum_const, card_univ, nsmul_eq_mul]
    rw [filter_mem_eq_inter, univ_inter, ← hd_def, ← hn_def, hnf]
    ring
  have hχ2 : ∑ a, χ a ^ 2 ≤ d := by
    have hsq : ∀ a, χ a ^ 2 = (if a ∈ Y then (1 : ℝ) else 0) * (1 - 2 * f) + f ^ 2 := by
      intro a
      by_cases h : a ∈ Y
      · simp [χ, h]
        ring
      · simp [χ, h]
    simp only [hsq, sum_add_distrib, ← sum_mul, hind, sum_const, card_univ, nsmul_eq_mul]
    rw [filter_mem_eq_inter, univ_inter, ← hd_def, ← hn_def]
    have hf0 : 0 ≤ f := by positivity
    nlinarith
  -- The centred count is the number of hits minus `T f`.
  have hX : ∀ w : Fin T → α,
      ∑ j, χ (w j) = ((univ.filter fun j ↦ w j ∈ Y).card : ℝ) - T * f := by
    intro w
    simp only [χ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_boole]
  have hTf : 2 * K ≤ T * f := by
    rw [hf_def, mul_div_assoc', le_div_iff₀ hnR]
    exact_mod_cast hT
  -- On `B` the centred count is at most `-T f / 2`.
  have hbad : ∀ w ∈ B, (T * f / 2) ^ 2 ≤ (∑ j, χ (w j)) ^ 2 := by
    intro w hw
    rw [hX]
    have hlt : ((univ.filter fun j ↦ w j ∈ Y).card : ℝ) < K := by
      exact_mod_cast (mem_filter.1 hw).2
    have h1 : ((univ.filter fun j ↦ w j ∈ Y).card : ℝ) - T * f ≤ -(T * f / 2) := by linarith
    have h2 : 0 ≤ T * f / 2 := by positivity
    nlinarith
  have hmom : (B.card : ℝ) * (T * f / 2) ^ 2 ≤ T * (n : ℝ) ^ (T - 1) * d := by
    calc (B.card : ℝ) * (T * f / 2) ^ 2 ≤ ∑ w ∈ B, (∑ j, χ (w j)) ^ 2 := by
          rw [← nsmul_eq_mul]
          exact card_nsmul_le_sum B _ _ hbad
      _ ≤ ∑ w : Fin T → α, (∑ j, χ (w j)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ ↦ sq_nonneg _
      _ = T * (n : ℝ) ^ (T - 1) * ∑ a, χ a ^ 2 := sum_sum_apply_sq χ hχ T
      _ ≤ T * (n : ℝ) ^ (T - 1) * d := by gcongr
  -- Rescale: multiply by `4 n² / (T d)`.
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT0.ne'
  simp only [Nat.succ_sub_one] at hmom
  have hpos : (0 : ℝ) < (T' + 1 : ℕ) * d / (4 * n ^ 2) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc (B.card : ℝ) * ((T' + 1 : ℕ) * d) * ((T' + 1 : ℕ) * d / (4 * n ^ 2))
        = (B.card : ℝ) * ((T' + 1 : ℕ) * f / 2) ^ 2 * n ^ 0 := by
          rw [hf_def]
          field_simp
          ring
    _ ≤ (T' + 1 : ℕ) * (n : ℝ) ^ T' * d * n ^ 0 := by gcongr
    _ = 4 * (n : ℝ) ^ (T' + 1 + 1) * ((T' + 1 : ℕ) * d / (4 * n ^ 2)) := by
          field_simp
          ring

/-- **Markov's inequality, counted**: if values in `[0, M]` sum to at least `2/5` of the
maximum `M |ι|`, then at least a quarter of them are at least `M / 5`. -/
theorem card_le_four_mul_filter {ι : Type*} [Fintype ι] (g : ι → ℝ) {M : ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hgM : ∀ i, g i ≤ M)
    (hsum : 2 / 5 * M * Fintype.card ι ≤ ∑ i, g i) :
    (Fintype.card ι : ℝ) ≤ 4 * (univ.filter fun i ↦ M ≤ 5 * g i).card := by
  classical
  by_cases hM : M ≤ 0
  · rw [filter_true_of_mem fun i _ ↦ by linarith [hg0 i], card_univ]
    have : (0 : ℝ) ≤ Fintype.card ι := by positivity
    linarith
  push Not at hM
  set A := univ.filter fun i ↦ M ≤ 5 * g i
  set A' := univ.filter fun i ↦ ¬M ≤ 5 * g i
  have hsplit := sum_filter_add_sum_filter_not univ (fun i ↦ M ≤ 5 * g i) g
  have hcard : (A.card : ℝ) + A'.card = Fintype.card ι := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) fun i ↦ M ≤ 5 * g i
  have h1 : ∑ i ∈ A, g i ≤ A.card * M := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ ↦ hgM i
  have h2 : ∑ i ∈ A', g i ≤ A'.card * (M / 5) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
    have := (mem_filter.1 hi).2
    linarith
  nlinarith

end ECDLog

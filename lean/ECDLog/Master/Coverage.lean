import ECDLog.Master.Algorithm
import Mathlib.Algebra.Order.Chebyshev

/-!
# Coverage by the master factor bases

Lemma 10 of the paper: if the expected factor-base size `L = n τ / h` is at least
`max(n^{1/m}, 10 m)`, every target `R` has a decomposition `R = A₁ + ⋯ + A_m` with `Aᵢ ∈ Fᵢ` for
at least `2/5` of the seeds. Probabilities over the seed are stated as counts of seeds.

## Main results

* `ECDLog.Master.coverage`: Lemma 10.
-/

namespace ECDLog.Master

open Finset

variable {E : Type} [AddCommGroup E] [Fintype E] {ℓ m s τ : ℕ}

/-- Counting tuples coordinatewise: `#{σ | ∀ i, pᵢ(σᵢ)} = ∏ᵢ #{y | pᵢ y}`. -/
theorem card_filter_forall {Y : Type*} [Fintype Y] (p : Fin m → Y → Prop)
    [∀ i, DecidablePred (p i)] :
    (univ.filter fun σ : Fin m → Y ↦ ∀ i, p i (σ i)).card = ∏ i, (univ.filter (p i)).card := by
  classical
  rw [← Fintype.card_piFinset]
  congr 1
  ext σ
  simp [Fintype.mem_piFinset]

/-- `(1 + 1/L)^m ≤ 10/9` for `L ≥ 10 m`, in the form `(L + 1)^m ≤ (10/9) L^m`. -/
theorem add_one_pow_le {Lv : ℝ} {m : ℕ} (hL : 10 * m ≤ Lv) (hL0 : 0 < Lv) :
    (Lv + 1) ^ m ≤ 10 / 9 * Lv ^ m := by
  -- Bernoulli: `(1 - 1/(L+1))^m ≥ 1 - m/(L+1) ≥ 9/10`.
  have hb := one_add_mul_le_pow (a := -(1 / (Lv + 1))) (by
    have : 0 ≤ 1 / (Lv + 1) := by positivity
    have : 1 / (Lv + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) m
  have h1 : 1 + -(1 / (Lv + 1)) = Lv / (Lv + 1) := by field_simp; ring
  rw [h1, div_pow] at hb
  have h2 : (9 / 10 : ℝ) ≤ 1 + m * -(1 / (Lv + 1)) := by
    rw [mul_neg, ← sub_eq_add_neg, mul_one_div, le_sub_comm, div_le_iff₀ (by linarith)]
    nlinarith
  have h3 := h2.trans hb
  rw [le_div_iff₀ (by positivity)] at h3
  linarith

/-- Every target has a decomposition for at least two fifths of the seeds. -/
theorem coverage [Fact s.Prime] (rep : E → Fin ℓ → Bool) (hrep : Function.Injective rep)
    (hs : 2 ^ ℓ ≤ s) (hτ : τ ≤ s) (hm : 2 ≤ m)
    (hL : max ((Fintype.card E : ℝ) ^ (1 / m : ℝ)) (10 * m) ≤
      Fintype.card E * τ / s) (R : E) :
    (2 / 5 : ℝ) * Fintype.card (Seed m s) ≤
      Nat.card {σ : Seed m s // (decompSet rep σ τ R).Nonempty} := by
  classical
  let enc (A : E) : ZMod s := ofBits (rep A)
  have henc : Function.Injective enc := by
    intro A B hab
    apply hrep
    have heq := congrArg ZMod.val hab
    change ((ofBits (rep A) : ZMod s).val) = (ofBits (rep B) : ZMod s).val at heq
    rw [ZMod.val_natCast_of_lt ((ofBits_lt_two_pow _).trans_le hs),
      ZMod.val_natCast_of_lt ((ofBits_lt_two_pow _).trans_le hs)] at heq
    simpa only [toBits_ofBits] using congrArg (toBits ℓ) heq
  have card_agree_le (A : Fin m → E) (R : E) {J : Finset (Fin m)} (hJ : J ≠ univ) :
      (univ.filter fun B : Fin m → E ↦
          (∑ i, B i = R) ∧ ∀ i ∈ J, B i = A i).card ≤
        (Fintype.card E) ^ (m - #J - 1) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ J := by
      by_contra h
      exact hJ (eq_univ_of_forall fun i ↦ by_contra fun hi ↦ h ⟨i, hi⟩)
    set K := (univ \ J).erase i₀
    have hK : #K = m - #J - 1 := by
      rw [card_erase_of_mem (by simpa using hi₀), card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin]
    -- Restrict to the positions of `K`; the entry at `i₀` is then fixed by the sum.
    let f : {B // B ∈ univ.filter fun B : Fin m → E ↦
        (∑ i, B i = R) ∧ ∀ i ∈ J, B i = A i} → (K → E) :=
      fun B k ↦ B.1 k
    have hf : Function.Injective f := by
      rintro ⟨B, hB⟩ ⟨B', hB'⟩ h
      simp only [mem_filter, mem_univ, true_and] at hB hB'
      have hne : ∀ i, i ≠ i₀ → B i = B' i := by
        intro i hi
        by_cases hiJ : i ∈ J
        · rw [hB.2 i hiJ, hB'.2 i hiJ]
        · have hiK : i ∈ K := by simp [K, hi, hiJ]
          exact congrFun h ⟨i, hiK⟩
      have hsum : B i₀ + ∑ i ∈ univ.erase i₀, B i = B' i₀ + ∑ i ∈ univ.erase i₀, B' i := by
        rw [add_sum_erase _ _ (mem_univ _), add_sum_erase _ _ (mem_univ _), hB.1, hB'.1]
      rw [sum_congr rfl fun i hi ↦ hne i (ne_of_mem_erase hi)] at hsum
      have h₀ : B i₀ = B' i₀ := add_right_cancel hsum
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : i = i₀
      · subst hi
        exact h₀
      · exact hne i hi
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, hK] at this
    exact this
  have hs2 : 2 ≤ s := (Fact.out : s.Prime).two_le
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set n : ℕ := Fintype.card E with hn_def
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast Fintype.card_pos (α := E)
  set ρ : ℝ := τ / s with hρ_def
  set Lv : ℝ := n * ρ with hLv_def
  have hLv : (Fintype.card E : ℝ) * τ / s = Lv := by
    rw [hLv_def, hn_def, hρ_def]
    ring
  rw [hLv] at hL
  have hL1 : (Fintype.card E : ℝ) ^ (1 / m : ℝ) ≤ Lv := (le_max_left _ _).trans hL
  have hL2 : 10 * (m : ℝ) ≤ Lv := (le_max_right _ _).trans hL
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLv0 : 0 < Lv := by linarith
  have hρ0 : 0 < ρ := by
    by_contra h
    have : Lv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le (not_lt.1 h)
    linarith
  -- The decompositions and their number `X σ` for a seed `σ`.
  set Y := (ZMod s)ˣ × ZMod s
  set T : Finset (Fin m → E) := univ.filter fun A ↦ ∑ i, A i = R with hT_def
  let pass : (Fin m → E) → (Fin m → Y) → Prop := fun A σ ↦ ∀ i, hash (σ i) (enc (A i)) < τ
  let X : (Fin m → Y) → ℕ := fun σ ↦ (T.filter fun A ↦ pass A σ).card
  have hcard : Nat.card {σ : Fin m → Y // (decompSet rep σ τ R).Nonempty} =
      (univ.filter fun σ ↦ 0 < X σ).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext σ
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, X, card_pos, filter_nonempty_iff, T, pass, mem_filter,
      Set.Nonempty, decompSet, factorBase, Set.mem_ofPred_eq, enc, and_comm]
  rw [hcard]
  -- Counting seeds.
  let cnt : ZMod s → ZMod s → ℕ := fun z w ↦
    (univ.filter fun y : Y ↦ hash y z < τ ∧ hash y w < τ).card
  have hcardY : (Fintype.card Y : ℝ) = (s - 1) * s := by
    simp only [Y, Fintype.card_prod, ZMod.card_units, ZMod.card]
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)]
    ring
  have hY0 : (0 : ℝ) < Fintype.card Y := by
    rw [hcardY]
    have : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
    nlinarith
  set N : ℝ := (Fintype.card (Fin m → Y) : ℝ) with hN_def
  have hN : N = (Fintype.card Y : ℝ) ^ m := by
    rw [hN_def, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  -- The pair counts, normalized: `ρ` on the diagonal, at most `ρ²` off it.
  have hq (A B : Fin m → E) (i : Fin m) :
      (cnt (enc (A i)) (enc (B i)) : ℝ) ≤
        Fintype.card Y * (if A i = B i then ρ else ρ ^ 2) := by
    rw [hcardY, hρ_def]
    split_ifs with h
    · simp only [cnt, h, and_self]
      rw [card_hash_lt _ hτ]
      push_cast [Nat.cast_sub (show 1 ≤ s by omega)]
      field_simp
      rfl
    · simp only [cnt]
      rw [card_hash_lt_pair (fun h' ↦ h (henc h')) hτ]
      have hτR : (τ : ℝ) ≤ s := by exact_mod_cast hτ
      rcases Nat.eq_zero_or_pos τ with h0 | h0
      · simp [h0]
      push_cast [Nat.cast_sub (show 1 ≤ τ by omega)]
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ τ := by positivity
      nlinarith [mul_nonneg (mul_nonneg hsR.le this) (sub_nonneg.2 hτR)]
  -- First moment: `∑_σ X σ = |T| ((s - 1) τ)^m`, i.e. `E[X] = |T| ρ^m`.
  have hE1 : (∑ σ, X σ : ℕ) = #T * ((s - 1) * τ) ^ m := by
    simp only [X, card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [← card_filter]
    refine (card_filter_forall (fun i y ↦ hash y (enc (A i)) < τ)).trans ?_
    simp [card_hash_lt _ hτ]
  -- Second moment: `∑_σ X σ² = ∑_{A, B ∈ T} ∏ᵢ cnt(Aᵢ, Bᵢ)`.
  have hE2 : (∑ σ, X σ ^ 2 : ℕ) =
      ∑ A ∈ T, ∑ B ∈ T, ∏ i, cnt (enc (A i)) (enc (B i)) := by
    have hsq (σ : Fin m → Y) :
        X σ ^ 2 = ∑ A ∈ T, ∑ B ∈ T, if pass A σ ∧ pass B σ then 1 else 0 := by
      simp only [X, card_filter, sq, sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
    simp_rw [hsq]
    rw [sum_comm]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun B _ ↦ ?_
    rw [← card_filter]
    refine Eq.trans ?_ (card_filter_forall fun i y ↦
      hash y (enc (A i)) < τ ∧ hash y (enc (B i)) < τ)
    congr 1
    ext σ
    simp [pass, forall_and]
  -- Bounding the second moment, grouping the pairs `(A, B)` by their agreement set.
  let ag : (Fin m → E) → (Fin m → E) → Finset (Fin m) := fun A B ↦
    univ.filter fun i ↦ A i = B i
  set D : ℝ := 1 + (Lv + 1) ^ m / n with hD_def
  have hinner (A : Fin m → E) :
      ∑ B ∈ T, ρ ^ #(ag A B) * (ρ ^ 2) ^ (m - #(ag A B)) ≤ ρ ^ m * D := by
    rw [← sum_fiberwise_of_maps_to (g := ag A) (t := univ.powerset)
      fun B _ ↦ mem_powerset.2 (subset_univ _)]
    have hterm (J : Finset (Fin m)) :
        ∑ B ∈ T with ag A B = J, ρ ^ #(ag A B) * (ρ ^ 2) ^ (m - #(ag A B)) ≤
          (if J = univ then ρ ^ m else 0) +
            ρ ^ m / n * (1 ^ #J * Lv ^ (#(univ : Finset (Fin m)) - #J)) := by
      rw [sum_congr rfl fun B hB ↦ by rw [(mem_filter.1 hB).2], sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ ρ ^ m / n * (1 ^ #J * Lv ^ (#(univ : Finset (Fin m)) - #J)) := by
        positivity
      split_ifs with hJ
      · -- Full agreement: `B = A`.
        subst hJ
        have hle : #(T.filter fun B ↦ ag A B = univ) ≤ 1 := by
          refine card_le_one.2 fun B hB B' hB' ↦ ?_
          have h1 := (mem_filter.1 hB).2
          have h2 := (mem_filter.1 hB').2
          funext i
          have e1 : A i = B i := by
            have : i ∈ ag A B := h1 ▸ mem_univ i
            exact (mem_filter.1 this).2
          have e2 : A i = B' i := by
            have : i ∈ ag A B' := h2 ▸ mem_univ i
            exact (mem_filter.1 this).2
          rw [← e1, ← e2]
        simp only [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
        have : (#(T.filter fun B ↦ ag A B = univ) : ℝ) ≤ 1 := by exact_mod_cast hle
        have h₁ := pow_pos hρ0 m
        have h₂ : 0 ≤ ρ ^ m / n * 1 ^ m := by positivity
        nlinarith
      · -- Agreement on a proper subset `J`: at most `n^{m - |J| - 1}` such `B`.
        have hJlt : #J < m := by
          have := card_lt_card (ssubset_univ_iff.2 hJ)
          simpa using this
        have hle : #(T.filter fun B ↦ ag A B = J) ≤ n ^ (m - #J - 1) := by
          refine (card_le_card ?_).trans (card_agree_le A R hJ)
          intro B hB
          obtain ⟨hBT, hBJ⟩ := mem_filter.1 hB
          refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 hBT).2, fun i hi ↦ ?_⟩
          rw [← hBJ] at hi
          exact ((mem_filter.1 hi).2).symm
        obtain ⟨k, hk⟩ : ∃ k, m - #J = k + 1 := ⟨m - #J - 1, by omega⟩
        have hmJ : m = #J + (k + 1) := by omega
        have hk' : m - #J - 1 = k := by omega
        rw [hk'] at hle
        rw [card_univ, Fintype.card_fin, hk]
        have : (#(T.filter fun B ↦ ag A B = J) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hle
        calc (#(T.filter fun B ↦ ag A B = J) : ℝ) * (ρ ^ #J * (ρ ^ 2) ^ (k + 1))
            ≤ (n : ℝ) ^ k * (ρ ^ #J * (ρ ^ 2) ^ (k + 1)) := by gcongr
          _ = ρ ^ m / n * (1 ^ #J * Lv ^ (k + 1)) := by
            have hρm : ρ ^ m = ρ ^ #J * ρ ^ (k + 1) := by rw [← pow_add, ← hmJ]
            rw [hρm, hLv_def]
            field_simp
            ring
          _ ≤ _ := le_add_of_nonneg_left le_rfl
    calc _ ≤ ∑ J ∈ (univ : Finset (Fin m)).powerset, ((if J = univ then ρ ^ m else 0) +
          ρ ^ m / n * (1 ^ #J * Lv ^ (#(univ : Finset (Fin m)) - #J))) :=
          sum_le_sum fun J _ ↦ hterm J
      _ = ρ ^ m * D := by
        rw [sum_add_distrib, sum_ite_eq' _ _ (fun _ ↦ ρ ^ m), ite_eq_left (mem_powerset_self _),
          ← mul_sum, sum_pow_mul_eq_add_pow, card_univ, Fintype.card_fin, hD_def]
        ring
  have hE2R : (∑ σ, (X σ : ℝ) ^ 2) ≤ N * (#T * ρ ^ m * D) := by
    have : (∑ σ, (X σ : ℝ) ^ 2) = ((∑ σ, X σ ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [this, hE2]
    push_cast
    calc (∑ A ∈ T, ∑ B ∈ T, ∏ i, (cnt (enc (A i)) (enc (B i)) : ℝ))
        ≤ ∑ A ∈ T, ∑ B ∈ T, (Fintype.card Y : ℝ) ^ m *
            (ρ ^ #(ag A B) * (ρ ^ 2) ^ (m - #(ag A B))) := by
          refine sum_le_sum fun A _ ↦ sum_le_sum fun B _ ↦ ?_
          calc (∏ i, (cnt (enc (A i)) (enc (B i)) : ℝ))
              ≤ ∏ i, ((Fintype.card Y : ℝ) * (if A i = B i then ρ else ρ ^ 2)) :=
                prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hq A B i
            _ = _ := by
              rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const,
                prod_const]
              congr 3
              have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ A i = B i)
              rw [card_univ, Fintype.card_fin] at h
              change #(ag A B) + _ = m at h
              omega
      _ = (Fintype.card Y : ℝ) ^ m * ∑ A ∈ T, ∑ B ∈ T,
            ρ ^ #(ag A B) * (ρ ^ 2) ^ (m - #(ag A B)) := by
          simp_rw [mul_sum]
      _ ≤ (Fintype.card Y : ℝ) ^ m * ∑ _A ∈ T, ρ ^ m * D := by
          gcongr with A hA
          exact hinner A
      _ = N * (#T * ρ ^ m * D) := by
          rw [hN, sum_const, nsmul_eq_mul]
          ring
  have hE1R : (∑ σ, (X σ : ℝ)) = N * (#T * ρ ^ m) := by
    have : (∑ σ, (X σ : ℝ)) = ((∑ σ, X σ : ℕ) : ℝ) := by push_cast; rfl
    rw [this, hE1, hN, hcardY, hρ_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one, div_pow, mul_pow, mul_pow]
    field_simp
  -- Cauchy–Schwarz over the seeds with `X σ > 0`.
  set Pos := univ.filter fun σ : Fin m → Y ↦ 0 < X σ
  have hCS : (∑ σ, (X σ : ℝ)) ^ 2 ≤ #Pos * ∑ σ, (X σ : ℝ) ^ 2 := by
    have h1 : (∑ σ, (X σ : ℝ)) = ∑ σ ∈ Pos, (X σ : ℝ) := by
      refine (sum_filter_of_ne fun σ _ h ↦ ?_).symm
      exact Nat.pos_of_ne_zero (by exact_mod_cast h)
    rw [h1]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    gcongr
    exact subset_univ _
  have hT : #T = n ^ (m - 1) := by
    have hmpos : 0 < m := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    let e : {A : Fin (k + 1) → E // ∑ i, A i = R} ≃ (Fin k → E) :=
      { toFun := fun A ↦ Fin.tail A.val
        invFun := fun A ↦ ⟨Fin.cons (R - ∑ i, A i) A, by simp [Fin.sum_univ_succ]⟩
        left_inv := by
          intro A
          apply Subtype.ext
          funext i
          induction i using Fin.cases with
          | zero =>
            have hsum := A.property
            rw [Fin.sum_univ_succ] at hsum
            exact sub_eq_of_eq_add hsum.symm
          | succ i => rfl
        right_inv := fun _ ↦ rfl }
    rw [hT_def, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    simp [hn_def]
  have hμeq : (#T : ℝ) * ρ ^ m = Lv ^ m / n := by
    have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [hT, Nat.cast_pow, hLv_def, mul_pow, hpow]
    field_simp
  have hμ : 0 < (#T : ℝ) * ρ ^ m := by
    rw [hμeq]
    positivity
  have hD0 : 0 < D := by positivity
  have hN0 : 0 < N := by rw [hN]; positivity
  have hPos : N * (#T * ρ ^ m) ≤ #Pos * D := by
    have := hCS.trans (mul_le_mul_of_nonneg_left hE2R (by positivity))
    rw [hE1R] at this
    have hNμ : 0 < N * (#T * ρ ^ m) := mul_pos hN0 hμ
    refine le_of_mul_le_mul_right ?_ hNμ
    calc N * (#T * ρ ^ m) * (N * (#T * ρ ^ m)) = (N * (#T * ρ ^ m)) ^ 2 := by ring
      _ ≤ #Pos * (N * (#T * ρ ^ m * D)) := this
      _ = #Pos * D * (N * (#T * ρ ^ m)) := by ring
  -- The numerical bound `μ / D ≥ 2/5`.
  have hLm : (Fintype.card E : ℝ) ≤ Lv ^ m := by
    calc (Fintype.card E : ℝ) = ((Fintype.card E : ℝ) ^ (1 / m : ℝ)) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
            inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ Lv ^ m := by gcongr
  have hnum : 2 / 5 ≤ (#T : ℝ) * ρ ^ m / D := by
    rw [hμeq, le_div_iff₀ hD0, hD_def]
    have hμ1 : (1 : ℝ) ≤ Lv ^ m / n := by
      rw [le_div_iff₀ hn0, one_mul, hn_def]
      exact hLm
    have hQ := div_le_div_of_nonneg_right (add_one_pow_le hL2 hLv0) hn0.le
    rw [mul_div_assoc] at hQ
    linarith
  calc 2 / 5 * N ≤ (#T * ρ ^ m / D) * N := mul_le_mul_of_nonneg_right hnum hN0.le
    _ ≤ #Pos := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
      calc (#T : ℝ) * ρ ^ m * N = N * (#T * ρ ^ m) := by ring
        _ ≤ _ := hPos

end ECDLog.Master

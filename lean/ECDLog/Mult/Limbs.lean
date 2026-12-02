import ECDLog.BTN.Encoding
import ECDLog.Mult.DFT

/-!
# Limbs, digits and products

Arithmetic facts behind Lemma 6 (Correctness):

* `ECDLog.sum_limbVal`: cutting a word into limbs of `k` bits and recombining them in base `2^k`
  gives the word back;
* `ECDLog.sum_digits_lt`, `ECDLog.eq_of_sum_digits_eq`: base-`B` digit expansions are bounded
  and unique;
* `ECDLog.sum_convolution_mul_pow`: evaluating a convolution at `X` gives the product of the
  evaluations.
-/

namespace ECDLog

open Finset

theorem ofBits_lt_two_pow_of_eq_false {D k : ℕ} {u : Fin D → Bool}
    (h : ∀ b : Fin D, k ≤ b.val → u b = false) : ofBits u < 2 ^ k := by
  induction D with
  | zero => simp
  | succ D ih =>
    by_cases hD : k ≤ D
    · rw [ofBits_castSucc, h (Fin.last D) (by simpa using hD)]
      simpa using ih (u := Fin.init u) fun b hb ↦ h b.castSucc hb
    · exact (ofBits_lt_two_pow u).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem ofBits_eq_zero_of_eq_false {D : ℕ} {u : Fin D → Bool} (h : ∀ b, u b = false) :
    ofBits u = 0 := by
  simp [ofBits, h]

/-- Base-`B` expansions with digits below `B` are below `B^m`. -/
theorem sum_digits_lt {B m : ℕ} {u : ℕ → ℕ} (hu : ∀ ℓ < m, u ℓ < B) :
    ∑ ℓ ∈ range m, u ℓ * B ^ ℓ < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have h₁ := ih fun ℓ hℓ ↦ hu ℓ (by omega)
    have h₂ : (u m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ (hu m (by omega))
    nlinarith

/-- Base-`B` expansions with digits below `B` are unique. -/
theorem eq_of_sum_digits_eq {B m : ℕ} {u v : ℕ → ℕ} (hu : ∀ ℓ < m, u ℓ < B)
    (hv : ∀ ℓ < m, v ℓ < B) (h : ∑ ℓ ∈ range m, u ℓ * B ^ ℓ = ∑ ℓ ∈ range m, v ℓ * B ^ ℓ) :
    ∀ ℓ < m, u ℓ = v ℓ := by
  induction m with
  | zero => intro ℓ hℓ; omega
  | succ m ih =>
    have hB : 0 < B ^ m := pow_pos (by have := hu m (by omega); omega) m
    have su := sum_digits_lt (m := m) fun ℓ hℓ ↦ hu ℓ (by omega)
    have sv := sum_digits_lt (m := m) fun ℓ hℓ ↦ hv ℓ (by omega)
    rw [sum_range_succ, sum_range_succ] at h
    have hm : u m = v m := by
      have e₁ : (∑ ℓ ∈ range m, u ℓ * B ^ ℓ + u m * B ^ m) / B ^ m = u m := by
        rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt su, zero_add]
      have e₂ : (∑ ℓ ∈ range m, v ℓ * B ^ ℓ + v m * B ^ m) / B ^ m = v m := by
        rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt sv, zero_add]
      rw [← e₁, ← e₂, h]
    rw [hm] at h
    intro ℓ hℓ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ with hℓ | rfl
    · exact ih (fun ℓ hℓ ↦ hu ℓ (by omega)) (fun ℓ hℓ ↦ hv ℓ (by omega)) (by omega) ℓ hℓ
    · exact hm

/-! ### Limbs -/

/-- Limb `m` of width `k` of a `D`-bit word `w`, stored in an `S`-bit word. -/
def limbVal (k S D m : ℕ) (w : Fin D → Bool) : ℕ :=
  ofBits fun b : Fin S ↦ if h : b.val < k ∧ m * k + b < D then w ⟨m * k + b, h.2⟩ else false

variable {k S D : ℕ} {w : Fin D → Bool}

theorem limbVal_lt (m : ℕ) : limbVal k S D m w < 2 ^ k :=
  ofBits_lt_two_pow_of_eq_false fun b hb ↦ by simp [show ¬ b.val < k by omega]

theorem limbVal_eq_zero {m : ℕ} (hm : D ≤ m * k) : limbVal k S D m w = 0 :=
  ofBits_eq_zero_of_eq_false fun b ↦ by simp [show ¬ m * k + b.val < D by omega]

/-- The bits of `w`, as numbers, `0` from `D` on. -/
private def bitNat (w : Fin D → Bool) (i : ℕ) : ℕ :=
  if h : i < D then (w ⟨i, h⟩).toNat else 0

private theorem limbVal_eq_sum (hkS : k ≤ S) (m : ℕ) :
    limbVal k S D m w = ∑ b ∈ range k, bitNat w (m * k + b) * 2 ^ b := by
  rw [limbVal, ofBits_eq_sum_range, ← sum_subset (range_mono hkS)]
  · refine sum_congr rfl fun b hb ↦ ?_
    have hb := mem_range.1 hb
    by_cases hD : m * k + b < D <;> simp [bitNat, hb, hD, show b < S by omega]
  · intro b _ hbk
    have : ¬ b < k := by simpa using hbk
    simp [this]

/-- **Limb decomposition**: recombining the limbs of `w` in base `2^k` gives `w` back. -/
theorem sum_limbVal (hkS : k ≤ S) {M : ℕ} (hD : D ≤ M * k) :
    ∑ m ∈ range M, limbVal k S D m w * (2 ^ k) ^ m = ofBits w := by
  have h₁ : ofBits w = ∑ i ∈ range (M * k), bitNat w i * 2 ^ i := by
    rw [ofBits_eq_sum_range, ← sum_subset (range_mono hD)]
    · rfl
    · intro i _ hi
      have : ¬ i < D := by simpa using hi
      simp [bitNat, this]
  rw [h₁, sum_range_mul_eq (fun i ↦ bitNat w i * 2 ^ i) M k, sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [limbVal_eq_sum hkS, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm k m, pow_add, ← pow_mul, mul_comm k m]
  ring

/-! ### Convolutions as products -/

theorem sum_convolution_mul_pow {A : Type*} [CommRing A] {x y : ℕ → A} {n L : ℕ} (hn : 0 < n)
    (hx : ∀ j, n ≤ j → x j = 0) (hy : ∀ j, n ≤ j → y j = 0) (hL : 2 * n - 1 ≤ L) (X : A) :
    ∑ ℓ ∈ range L, convolution x y ℓ * X ^ ℓ =
      (∑ i ∈ range L, x i * X ^ i) * ∑ j ∈ range L, y j * X ^ j := by
  have hconv (j : ℕ) : (toPoly x n * toPoly y n).coeff j = convolution x y j := by
    rw [Polynomial.coeff_mul, convolution]
    simp [coeff_toPoly hx, coeff_toPoly hy]
  have hdeg : (toPoly x n * toPoly y n).natDegree < L := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have := natDegree_toPoly_lt (x := x) hn
    have := natDegree_toPoly_lt (x := y) hn
    omega
  have hx' : (toPoly x n).natDegree < L := (natDegree_toPoly_lt hn).trans_le (by omega)
  have hy' : (toPoly y n).natDegree < L := (natDegree_toPoly_lt hn).trans_le (by omega)
  simp_rw [← hconv]
  rw [← Polynomial.eval_eq_sum_range' hdeg, Polynomial.eval_mul,
    Polynomial.eval_eq_sum_range' hx', Polynomial.eval_eq_sum_range' hy']
  simp [coeff_toPoly hx, coeff_toPoly hy]

/-- The natural-number version of `ECDLog.sum_convolution_mul_pow`. -/
theorem sum_convolution_mul_pow_nat {x y : ℕ → ℕ} {n L : ℕ} (hn : 0 < n)
    (hx : ∀ j, n ≤ j → x j = 0) (hy : ∀ j, n ≤ j → y j = 0) (hL : 2 * n - 1 ≤ L) (X : ℕ) :
    ∑ ℓ ∈ range L, convolution x y ℓ * X ^ ℓ =
      (∑ i ∈ range L, x i * X ^ i) * ∑ j ∈ range L, y j * X ^ j := by
  have h := sum_convolution_mul_pow (A := ℤ) (x := fun i ↦ (x i : ℤ)) (y := fun i ↦ (y i : ℤ))
    hn (fun j hj ↦ by simp [hx j hj]) (fun j hj ↦ by simp [hy j hj]) hL X
  have hc (ℓ : ℕ) : convolution (fun i ↦ (x i : ℤ)) (fun i ↦ (y i : ℤ)) ℓ =
      ((convolution x y ℓ : ℕ) : ℤ) := by
    simp [convolution]
  simp only [hc] at h
  exact_mod_cast h

end ECDLog

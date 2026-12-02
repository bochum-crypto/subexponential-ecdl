import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Discrete Fourier transforms over commutative rings

The algebra behind the multiplication network (Section 4.2 (Encoding for Integer Multiplication) of
the paper): Definition 6 (DFT over a ring), Lemma 3 (inversion), the convolution property used in
the proof of Lemma 6 (Correctness), Lemma 5 (four-step factorization), and Lemma 4
(a principal root of unity in `ℤ/(2^J + 1)`).

Vectors are functions `ℕ → A`; the transform of length `L` only reads the entries below `L`.

## Main definitions

* `ECDLog.IsPrincipalRoot ω L`: `ω` is a principal `L`-th root of unity.
* `ECDLog.dft ω L x`: the discrete Fourier transform `t ↦ ∑_{j<L} x_j ω^{jt}`.

## Main results

* `ECDLog.IsPrincipalRoot.dft_dft`: inversion, `L • x = DFT_{ω^{L-1}} (DFT_ω x)` below `L`.
* `ECDLog.dft_convolution`: the transform of a (non-wrapping) convolution is the pointwise
  product of the transforms.
* `ECDLog.dft_fourStep`: the four-step factorization.
* `ECDLog.isPrincipalRoot_of_pow_eq_neg_one`: `ω` with `ω^(2^μ) = -1` in a ring without
  `2`-torsion is a principal `2^(μ+1)`-th root of unity.
* `ECDLog.isPrincipalRoot_two_pow_zmod`: `2^(2J/L)` is a principal `L`-th root of unity in
  `ZMod (2^J + 1)` for `L` a power of two dividing `2J`.
-/

namespace ECDLog

open Finset

variable {A : Type*} [CommRing A]

/-- `ω` is a *principal `L`-th root of unity*: `ω^L = 1` and `∑_{i<L} ω^{ji} = 0` for all
`0 < j < L` (Definition 6). In rings with zero divisors the sum condition does not
follow from `ω^j ≠ 1`, so it is required directly. -/
structure IsPrincipalRoot (ω : A) (L : ℕ) : Prop where
  /-- `ω` is an `L`-th root of unity. -/
  pow_eq_one : ω ^ L = 1
  /-- The powers of `ω^j` cancel for `0 < j < L`. -/
  sum_eq_zero : ∀ j, 0 < j → j < L → ∑ i ∈ range L, ω ^ (j * i) = 0

/-- The discrete Fourier transform of length `L` with respect to `ω`:
`DFT_ω(x)_t = ∑_{j<L} x_j ω^{jt}`. -/
def dft (ω : A) (L : ℕ) (x : ℕ → A) (t : ℕ) : A :=
  ∑ j ∈ range L, x j * ω ^ (j * t)

theorem pow_mod_of_pow_eq_one {ω : A} {L : ℕ} (h : ω ^ L = 1) (n : ℕ) : ω ^ (n % L) = ω ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n L, pow_add, pow_mul, h, one_pow, mul_one]

namespace IsPrincipalRoot

variable {ω : A} {L : ℕ}

/-- The geometric sum `∑_{t<L} ω^{et}` only depends on `e` modulo `L`. -/
theorem sum_pow_mul_eq (h : IsPrincipalRoot ω L) (e : ℕ) :
    ∑ t ∈ range L, ω ^ (e * t) = if e % L = 0 then (L : A) else 0 := by
  have hmod (t : ℕ) : ω ^ (e * t) = ω ^ (e % L * t) := by
    rw [← pow_mod_of_pow_eq_one h.pow_eq_one (e * t),
      ← pow_mod_of_pow_eq_one h.pow_eq_one (e % L * t), Nat.mod_mul_mod]
  simp_rw [hmod]
  split_ifs with he
  · simp [he]
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    exact h.sum_eq_zero _ (Nat.pos_of_ne_zero he) (Nat.mod_lt _ hL)

/-- Inversion (Lemma 3): `L x_j = ∑_{t<L} DFT_ω(x)_t ω^{-jt}`, with
`ω^{-1} = ω^{L-1}`. If `L` is a unit, this recovers `x_j`. -/
theorem dft_dft (h : IsPrincipalRoot ω L) (x : ℕ → A) {j : ℕ} (hj : j < L) :
    dft (ω ^ (L - 1)) L (dft ω L x) j = L * x j := by
  have hL : 0 < L := by omega
  -- Exchange the sums: the exponent of `ω` is `(i + (L - 1) j) t`.
  have hterm (i : ℕ) : ∑ t ∈ range L, x i * ω ^ (i * t) * (ω ^ (L - 1)) ^ (t * j) =
      x i * ∑ t ∈ range L, ω ^ ((i + (L - 1) * j) * t) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    ring
  simp only [dft, sum_mul]
  rw [sum_comm]
  simp_rw [hterm, h.sum_pow_mul_eq]
  -- Modulo `L`, the exponent `i + (L - 1) j` is `i - j`.
  have hcond {i : ℕ} (hi : i < L) : (i + (L - 1) * j) % L = 0 ↔ i = j := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (show 1 ≤ L by omega)]
    rw [ZMod.natCast_self, zero_sub, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  rw [sum_eq_single_of_mem j (mem_range.2 hj)]
  · rw [ite_eq_left ((hcond hj).2 rfl), mul_comm]
  · intro i hi hij
    rw [ite_eq_right ((hcond (mem_range.1 hi)).not.2 hij), mul_zero]

end IsPrincipalRoot

/-- The *(acyclic) convolution* `c_j = ∑_{i + l = j} x_i y_l`. -/
def convolution {R : Type*} [Semiring R] (x y : ℕ → R) (j : ℕ) : R :=
  ∑ p ∈ antidiagonal j, x p.1 * y p.2

/-- The polynomial `∑_{i<n} x_i X^i`. -/
noncomputable def toPoly (x : ℕ → A) (n : ℕ) : Polynomial A :=
  ∑ i ∈ range n, Polynomial.monomial i (x i)

theorem coeff_toPoly {x : ℕ → A} {n : ℕ} (hx : ∀ j, n ≤ j → x j = 0) (j : ℕ) :
    (toPoly x n).coeff j = x j := by
  simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < n
  · rw [sum_eq_single_of_mem j (mem_range.2 hj) (fun i _ hij ↦ by simp [hij])]
    simp
  · rw [sum_eq_zero fun i hi ↦ by simp [show i ≠ j by rintro rfl; exact hj (mem_range.1 hi)],
      hx j (not_lt.1 hj)]

theorem natDegree_toPoly_lt {x : ℕ → A} {n : ℕ} (hn : 0 < n) : (toPoly x n).natDegree < n := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) ?_) (by omega)
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by simp at hi; omega)

theorem dft_eq_eval {ω : A} {L : ℕ} {x : ℕ → A} {p : Polynomial A} (hp : p.natDegree < L)
    (hx : ∀ j, p.coeff j = x j) (t : ℕ) : dft ω L x t = p.eval (ω ^ t) := by
  rw [dft, Polynomial.eval_eq_sum_range' hp]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hx, ← pow_mul, mul_comm t i]

/-- Convolution (used in the proof of Lemma 6): if `x` and `y` vanish from `n` on and
`2n - 1 ≤ L`, then `DFT_ω(c)_t = DFT_ω(x)_t DFT_ω(y)_t` for their convolution `c`. No property
of `ω` is needed. -/
theorem dft_convolution (ω : A) {L n : ℕ} {x y : ℕ → A} (hx : ∀ j, n ≤ j → x j = 0)
    (hy : ∀ j, n ≤ j → y j = 0) (hL : 2 * n - 1 ≤ L) (t : ℕ) :
    dft ω L (convolution x y) t = dft ω L x t * dft ω L y t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 (j : ℕ) : x j = 0 := hx j (Nat.zero_le j)
    simp [dft, convolution, hx0]
  have hconv (j : ℕ) : (toPoly x n * toPoly y n).coeff j = convolution x y j := by
    rw [Polynomial.coeff_mul, convolution]
    simp [coeff_toPoly hx, coeff_toPoly hy]
  have hdeg : (toPoly x n * toPoly y n).natDegree < L := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have := natDegree_toPoly_lt (x := x) hn
    have := natDegree_toPoly_lt (x := y) hn
    omega
  rw [dft_eq_eval hdeg hconv, Polynomial.eval_mul,
    dft_eq_eval ((natDegree_toPoly_lt hn).trans_le (by omega)) (coeff_toPoly hx),
    dft_eq_eval ((natDegree_toPoly_lt hn).trans_le (by omega)) (coeff_toPoly hy)]

/-- The first stage of the four-step factorization (Lemma 5):
`y_{j₂,t₁} = ω^{j₂t₁} ∑_{j₁<L₁} (ω^{L₂})^{j₁t₁} x_{L₂j₁+j₂}`. -/
def fourStepStage1 (ω : A) (L₁ L₂ : ℕ) (x : ℕ → A) (j₂ t₁ : ℕ) : A :=
  ω ^ (j₂ * t₁) * ∑ j₁ ∈ range L₁, (ω ^ L₂) ^ (j₁ * t₁) * x (L₂ * j₁ + j₂)

theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L₁ L₂ : ℕ) :
    ∑ j ∈ range (L₁ * L₂), f j = ∑ j₂ ∈ range L₂, ∑ j₁ ∈ range L₁, f (L₂ * j₁ + j₂) := by
  induction L₁ with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun j₂ _ ↦ ?_
    rw [sum_range_succ, mul_comm n L₂]

/-- **Four-step factorization** (Lemma 5): for `ω^{L₁L₂} = 1`,
`DFT_ω(x)_{t₁+L₁t₂} = ∑_{j₂<L₂} (ω^{L₁})^{j₂t₂} y_{j₂,t₁}`. -/
theorem dft_fourStep {ω : A} {L₁ L₂ : ℕ} (h : ω ^ (L₁ * L₂) = 1) (x : ℕ → A) (t₁ t₂ : ℕ) :
    dft ω (L₁ * L₂) x (t₁ + L₁ * t₂) =
      ∑ j₂ ∈ range L₂, (ω ^ L₁) ^ (j₂ * t₂) * fourStepStage1 ω L₁ L₂ x j₂ t₁ := by
  rw [dft, sum_range_mul_eq]
  refine sum_congr rfl fun j₂ _ ↦ ?_
  rw [fourStepStage1, mul_sum, mul_sum]
  refine sum_congr rfl fun j₁ _ ↦ ?_
  -- `(L₂j₁ + j₂)(t₁ + L₁t₂) = L₂j₁t₁ + j₂t₁ + L₁j₂t₂ + (L₁L₂)j₁t₂`.
  have hexp : (L₂ * j₁ + j₂) * (t₁ + L₁ * t₂) =
      L₁ * (j₂ * t₂) + (j₂ * t₁ + L₂ * (j₁ * t₁)) + L₁ * L₂ * (j₁ * t₂) := by ring
  rw [hexp, pow_add, pow_mul ω (L₁ * L₂), h, one_pow, mul_one, pow_add, pow_add, ← pow_mul,
    ← pow_mul]
  ring

theorem sum_range_two_mul_neg_one_pow (n : ℕ) : ∑ i ∈ range (2 * n), (-1 : A) ^ i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, pow_succ, pow_mul]
    simp

/-- If `ω^{2^μ} = -1`, then `ω` is a principal `2^{μ+1}`-th root of unity. -/
theorem isPrincipalRoot_of_pow_eq_neg_one {ω : A} {μ : ℕ} (hω : ω ^ 2 ^ μ = -1) :
    IsPrincipalRoot ω (2 ^ (μ + 1)) := by
  refine ⟨by rw [pow_succ, pow_mul, hω, neg_one_sq], fun j hj0 hjL ↦ ?_⟩
  -- Write `j = 2^v j'` with `j'` odd, and put `h = 2^{μ-v}`, so that `ω^{jh} = -1`.
  obtain ⟨v, j', hj'odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := j) (by omega)
  have hv : v ≤ μ := by
    by_contra hv
    have : 2 ^ (μ + 1) ≤ 2 ^ v * j' :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (Nat.le_mul_of_pos_right _ hj'odd.pos)
    omega
  have hjh : (ω ^ (2 ^ v * j')) ^ 2 ^ (μ - v) = -1 := by
    rw [← pow_mul, mul_comm (2 ^ v), mul_assoc, ← pow_add, Nat.add_sub_cancel' hv, mul_comm,
      pow_mul, hω, hj'odd.neg_one_pow]
  -- Split the sum into `2^{v+1}` blocks of length `h`; the blocks alternate in sign.
  have hL : 2 ^ (μ + 1) = 2 * 2 ^ v * 2 ^ (μ - v) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hblock (i j₁ : ℕ) : ω ^ (2 ^ v * j' * (2 ^ (μ - v) * j₁ + i)) =
      (-1) ^ j₁ * (ω ^ (2 ^ v * j')) ^ i := by
    rw [pow_mul, pow_add, pow_mul, hjh]
  rw [hL, sum_range_mul_eq]
  refine sum_eq_zero fun i _ ↦ ?_
  simp_rw [hblock, ← sum_mul, sum_range_two_mul_neg_one_pow, zero_mul]

/-- Lemma 4 (Principal root for the multiplication network), with `J = 4k`: for `L = 2^{μ+1}`
dividing `2J`, `ω = 2^{2J/L}` is a principal `L`-th root of unity in `ZMod (2^J + 1)`. -/
theorem isPrincipalRoot_two_pow_zmod {J μ : ℕ} (hL : 2 ^ (μ + 1) ∣ 2 * J) :
    IsPrincipalRoot ((2 : ZMod (2 ^ J + 1)) ^ (2 * J / 2 ^ (μ + 1))) (2 ^ (μ + 1)) := by
  refine isPrincipalRoot_of_pow_eq_neg_one ?_
  rw [← pow_mul]
  have : 2 * J / 2 ^ (μ + 1) * 2 ^ μ = J := by
    obtain ⟨k, hk⟩ := hL
    rw [hk, Nat.mul_div_cancel_left _ (by positivity)]
    rw [pow_succ] at hk
    have : 0 < 2 ^ μ := by positivity
    nlinarith
  rw [this]
  have h0 : ((2 ^ J + 1 : ℕ) : ZMod (2 ^ J + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- For `J ≠ 0`, every power of two is a unit in `ZMod (2^J + 1)`; in particular the transform
length `L = 2^μ` is. -/
theorem isUnit_two_pow_zmod {J : ℕ} (hJ : J ≠ 0) (n : ℕ) : IsUnit ((2 : ZMod (2 ^ J + 1)) ^ n) := by
  refine IsUnit.pow n ?_
  rw [show (2 : ZMod (2 ^ J + 1)) = ((2 : ℕ) : ZMod (2 ^ J + 1)) by norm_num,
    ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.symm (Nat.coprime_two_right.2 (by simp [Nat.even_pow, hJ]))

end ECDLog

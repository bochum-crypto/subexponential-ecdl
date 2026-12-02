import ECDLog.Mult.Correct
import ECDLog.Mult.Params
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A linear-size, low-degree BTN for integer multiplication

Theorem 3 of the paper: the relation `a b = z` between `d`-bit `a`, `b` and a
`2d`-bit `z` has a parsimonious encoding with fewer than `550 (d + 1)` edges and degree below
`136 (d + 1)^{3/4}`.

The network is `ECDLog.MulNet.net` for the parameters `ECDLog.mulPrm d` of `ECDLog.MulParams`;
correctness is Lemma 6 (`ECDLog.MulNet.encodesParsimoniously`), the size bound
Lemma 7 (`ECDLog.MulNet.numEdges_net`, `ECDLog.MulNet.degree_net_le` and the estimates
below).
-/

namespace ECDLog

open MulParams

/-- The parameters of Section 4.2. -/
noncomputable def mulPrm (d : ℕ) : MulNet.Prm :=
  ⟨d, k d, J d, L₁ d, L₂ d, n d⟩

variable {d : ℕ}

theorem mulPrm_L (d : ℕ) : (mulPrm d).L = L d :=
  L₁_mul_L₂ d

theorem n_pos (hd : 1 ≤ d) : 0 < n d := by
  have := le_n_mul_k hd
  rcases Nat.eq_zero_or_pos (n d) with h | h
  · rw [h, zero_mul] at this
    omega
  · exact h

theorem one_le_μ (hd : 1 ≤ d) : 1 ≤ μ d := by
  have := four_le_logJ hd
  rw [μ]
  omega

theorem two_le_L₂ (hd : 1 ≤ d) : 2 ≤ L₂ d := by
  have := one_le_μ hd
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ L₂ d := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The parameters of Section 4.2 satisfy the conditions of the correctness proof. -/
theorem mulPrm_valid (hd : 1 ≤ d) : MulNet.Valid (mulPrm d) where
  k_pos := k_pos hd
  k_le := by
    have := J_eq_four_mul_k hd
    change k d ≤ J d + 1
    omega
  L₁_pos := by
    change 0 < L₁ d
    exact Nat.two_pow_pos _
  L₁_le := L₁_le_L₂ d
  two_le_L₂ := two_le_L₂ hd
  n_pos := n_pos hd
  d_le := le_n_mul_k hd
  two_n_le := by
    rw [mulPrm_L]
    exact two_mul_n_le_L hd
  root := by
    have hμ : μ d - 1 + 1 = μ d := by have := one_le_μ hd; omega
    have h := isPrincipalRoot_two_pow_zmod (J := J d) (μ := μ d - 1)
      (by rw [hμ]; exact L_dvd_two_mul_J hd)
    rw [hμ] at h
    change IsPrincipalRoot ((2 : ZMod (2 ^ J d + 1)) ^ (2 * J d / (mulPrm d).L)) (mulPrm d).L
    rw [mulPrm_L]
    exact h
  unit := by
    change IsUnit (((mulPrm d).L : ℕ) : ZMod (2 ^ J d + 1))
    rw [mulPrm_L, L, Nat.cast_pow, Nat.cast_ofNat]
    exact isUnit_two_pow_zmod (by have := sixteen_le_J hd; omega) _
  conv_lt _ _ ha hb ha0 hb0 ℓ := convolution_lt hd ha hb ha0 hb0 ℓ

/-! ### Lemma 7 -/

/-- The edge bound of Lemma 7: `4d + 8L(J+1) < 550 (d + 1)`. -/
theorem numEdges_lt (hd : 1 ≤ d) : 4 * d + 8 * L d * (J d + 1) < 550 * (d + 1) := by
  have h₂ := sixteen_le_J hd
  have h₃ := J_sq_lt hd
  rw [L_eq_k hd, J_eq_four_mul_k hd] at *
  nlinarith

/-- The degree bound of Lemma 7, to the fourth power:
`(2 L₂ (J + 1))^4 < 136^4 (d + 1)^3`. -/
theorem degree_pow_four_lt (hd : 1 ≤ d) :
    (2 * L₂ d * (J d + 1)) ^ 4 < 136 ^ 4 * (d + 1) ^ 3 := by
  have hL : L₂ d ^ 4 ≤ J d ^ 2 := by
    have := Nat.pow_le_pow_left (L₂_sq_le_J hd) 2
    rwa [← pow_mul] at this
  have hJ : (16 * (J d + 1)) ^ 4 ≤ (17 * J d) ^ 4 :=
    Nat.pow_le_pow_left (by have := sixteen_le_J hd; omega) 4
  have hJ6 : (J d ^ 2) ^ 3 < (256 * (d + 1)) ^ 3 :=
    Nat.pow_lt_pow_left (J_sq_lt hd) (by norm_num)
  have : 16 ^ 4 * (2 * L₂ d * (J d + 1)) ^ 4 < 16 ^ 4 * (136 ^ 4 * (d + 1) ^ 3) :=
    calc 16 ^ 4 * (2 * L₂ d * (J d + 1)) ^ 4 = 16 * L₂ d ^ 4 * (16 * (J d + 1)) ^ 4 := by ring
      _ ≤ 16 * J d ^ 2 * (17 * J d) ^ 4 := by gcongr
      _ = 16 * 17 ^ 4 * (J d ^ 2) ^ 3 := by ring
      _ < 16 * 17 ^ 4 * (256 * (d + 1)) ^ 3 := by gcongr
      _ = 16 ^ 4 * (136 ^ 4 * (d + 1) ^ 3) := by ring
  exact Nat.lt_of_mul_lt_mul_left this

/-- **Integer multiplication network** (Theorem 3). -/
theorem mulLang_hasParsimoniousEncoding (hd : 1 ≤ d) :
    HasParsimoniousEncoding (mulLang d) (550 * (d + 1)) (136 * ((d : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  have hP := mulPrm_valid hd
  have henc := MulNet.encodesParsimoniously hP
  refine ⟨⟨⟨MulNet.net (mulPrm d), Function.Embedding.inl, henc.toEncodes⟩, henc⟩, ?_, ?_⟩
  · have := numEdges_lt hd
    rw [← mulPrm_L] at this
    change ((MulNet.net (mulPrm d)).numEdges : ℝ) ≤ _
    rw [MulNet.numEdges_net]
    exact_mod_cast this.le
  · -- Compare fourth powers: `((d + 1)^{3/4})^4 = (d + 1)^3`.
    change ((MulNet.net (mulPrm d)).degree : ℝ) ≤ _
    have hdeg : ((MulNet.net (mulPrm d)).degree : ℝ) ≤ (2 * L₂ d * (J d + 1) : ℕ) := by
      exact_mod_cast MulNet.degree_net_le
    refine hdeg.trans (le_of_lt (lt_of_not_ge fun h ↦ ?_))
    have hy : (((d : ℝ) + 1) ^ (3 / 4 : ℝ)) ^ 4 = ((d : ℝ) + 1) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h4 := pow_le_pow_left₀ (by positivity) h 4
    rw [mul_pow, hy] at h4
    have := degree_pow_four_lt hd
    have : ((2 * L₂ d * (J d + 1) : ℕ) : ℝ) ^ 4 < 136 ^ 4 * ((d : ℝ) + 1) ^ 3 := by
      exact_mod_cast this
    linarith

end ECDLog

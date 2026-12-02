import ECDLog.Mult.DFT

/-!
# Parameters of the multiplication network

The parameters of paragraph "The multiplication network" in Section 4.2 (Encoding for Integer
Multiplication), and the bounds on them that the correctness and size proofs use. The principal root
is `ECDLog.isPrincipalRoot_two_pow_zmod` (Lemma 4 (Principal root for the multiplication network)).

For `d ≥ 1`:
* `J`: the least power of two with `J² ≥ 64 (d + 1)` (ring `ℤ/(2^J + 1)`),
* `k = J / 4` (limb width) and `n = ⌈d / k⌉` (number of limbs),
* `L = 2^μ = k`: the transform length, so `ω = 2^{2J/L} = 2^8`, split as `L₁ = 2^⌊μ/2⌋`,
  `L₂ = 2^⌈μ/2⌉`.
-/

namespace ECDLog

namespace MulParams

theorem exists_pow_sq_ge (d : ℕ) : ∃ j : ℕ, 64 * (d + 1) ≤ (2 ^ j) ^ 2 :=
  ⟨64 * (d + 1), by
    calc 64 * (d + 1) ≤ 2 ^ (64 * (d + 1)) := (Nat.lt_two_pow_self).le
      _ ≤ (2 ^ (64 * (d + 1))) ^ 2 := Nat.le_self_pow (by norm_num) _⟩

/-- `log₂ J`. -/
noncomputable def logJ (d : ℕ) : ℕ :=
  Nat.find (exists_pow_sq_ge d)

/-- `J`: the least power of two with `J² ≥ 64 (d + 1)`. -/
noncomputable def J (d : ℕ) : ℕ :=
  2 ^ logJ d

/-- The limb width `k = J / 4`. -/
noncomputable def k (d : ℕ) : ℕ :=
  J d / 4

/-- The number of limbs `n = ⌈d / k⌉`. -/
noncomputable def n (d : ℕ) : ℕ :=
  (d + k d - 1) / k d

/-- `μ = log₂ L = log₂ k`. -/
noncomputable def μ (d : ℕ) : ℕ :=
  logJ d - 2

/-- The transform length `L = k`. -/
noncomputable def L (d : ℕ) : ℕ :=
  2 ^ μ d

/-- `L₁ = 2^⌊μ/2⌋`. -/
noncomputable def L₁ (d : ℕ) : ℕ :=
  2 ^ (μ d / 2)

/-- `L₂ = 2^⌈μ/2⌉`. -/
noncomputable def L₂ (d : ℕ) : ℕ :=
  2 ^ ((μ d + 1) / 2)

theorem L₁_mul_L₂ (d : ℕ) : L₁ d * L₂ d = L d := by
  rw [L₁, L₂, L, ← pow_add]
  congr 1
  omega

/-! ### Bounds on the parameters -/

variable {d : ℕ}

theorem le_J_sq (d : ℕ) : 64 * (d + 1) ≤ J d ^ 2 :=
  Nat.find_spec (exists_pow_sq_ge d)

theorem four_le_logJ (hd : 1 ≤ d) : 4 ≤ logJ d := by
  by_contra h
  have h₁ := le_J_sq d
  have : J d ^ 2 ≤ (2 ^ 3) ^ 2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) 2
  norm_num at this
  omega

theorem k_eq (hd : 1 ≤ d) : k d = 2 ^ (logJ d - 2) := by
  have := four_le_logJ hd
  rw [k, J, show logJ d = (logJ d - 2) + 2 by omega, pow_add]
  norm_num

theorem J_eq_four_mul_k (hd : 1 ≤ d) : J d = 4 * k d := by
  have := four_le_logJ hd
  rw [k_eq hd, J, show logJ d = (logJ d - 2) + 2 by omega, pow_add]
  norm_num [mul_comm]

theorem k_pos (hd : 1 ≤ d) : 0 < k d := by
  rw [k_eq hd]
  positivity

/-- `J ≥ 16`. -/
theorem sixteen_le_J (hd : 1 ≤ d) : 16 ≤ J d :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ J d := Nat.pow_le_pow_right (by norm_num) (four_le_logJ hd)

/-- `J² < 256 (d + 1)`. -/
theorem J_sq_lt (hd : 1 ≤ d) : J d ^ 2 < 256 * (d + 1) := by
  have h4 := four_le_logJ hd
  -- By minimality, `(J / 2)² < 64 (d + 1)`.
  have hmin : ¬ 64 * (d + 1) ≤ (2 ^ (logJ d - 1)) ^ 2 :=
    Nat.find_min (exists_pow_sq_ge d) (show logJ d - 1 < logJ d by omega)
  have : J d = 2 * 2 ^ (logJ d - 1) := by
    rw [J, ← pow_succ']
    congr 1
    omega
  rw [this]
  nlinarith

theorem d_lt_k_sq (hd : 1 ≤ d) : d < k d ^ 2 := by
  have h := le_J_sq d
  rw [J_eq_four_mul_k hd] at h
  nlinarith

/-- There are at most `k` limbs. -/
theorem n_le_k (hd : 1 ≤ d) : n d ≤ k d := by
  have hk := k_pos hd
  have := d_lt_k_sq hd
  rw [n, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  have : d + k d - 1 < d + k d := by omega
  nlinarith

theorem μ_le (hd : 1 ≤ d) : μ d ≤ logJ d - 1 := by
  have h4 := four_le_logJ hd
  rw [μ]
  omega

theorem L_eq_k (hd : 1 ≤ d) : L d = k d := by
  rw [L, μ, k_eq hd]

/-- `L ≥ 2n`: each input fits in `L / 2` limbs. -/
theorem two_mul_n_le_L (hd : 1 ≤ d) : 2 * n d ≤ L d := by
  have hk := k_pos hd
  have hnk : n d * k d ≤ d + k d - 1 := Nat.div_mul_le_self _ _
  have hJ := le_J_sq d
  rw [J_eq_four_mul_k hd] at hJ
  rw [L_eq_k hd]
  refine Nat.le_of_mul_le_mul_right ?_ hk
  have : d + k d - 1 + 1 = d + k d := by omega
  nlinarith

/-- `L ∣ 2J`: hence `ω = 2^{2J/L}` is defined. -/
theorem L_dvd_two_mul_J (hd : 1 ≤ d) : L d ∣ 2 * J d := by
  have := μ_le hd
  rw [L, J, ← pow_succ']
  exact pow_dvd_pow 2 (by omega)

/-- `max(L₁, L₂) ≤ √J`. -/
theorem L₂_sq_le_J (hd : 1 ≤ d) : L₂ d ^ 2 ≤ J d := by
  have h4 := four_le_logJ hd
  have := μ_le hd
  rw [L₂, J, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem L₁_le_L₂ (d : ℕ) : L₁ d ≤ L₂ d :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Room for the product: the convolution coefficients of limb vectors with `n` limbs below `2^k`
are below `2^J`. -/
theorem convolution_lt (hd : 1 ≤ d) {a b : ℕ → ℕ} (ha : ∀ i, a i < 2 ^ k d)
    (hb : ∀ i, b i < 2 ^ k d) (ha0 : ∀ i, n d ≤ i → a i = 0) (_hb0 : ∀ i, n d ≤ i → b i = 0)
    (ℓ : ℕ) : convolution a b ℓ < 2 ^ J d := by
  classical
  set M := 2 ^ k d - 1
  have hM : 2 ^ k d = M + 1 := by have := Nat.one_le_two_pow (n := k d); omega
  -- Only the terms with a first index below `n` contribute, at most `n` of them.
  have hsum : convolution a b ℓ =
      ∑ p ∈ (Finset.antidiagonal ℓ).filter (fun p ↦ p.1 < n d), a p.1 * b p.2 := by
    rw [Finset.sum_filter, convolution]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [ha0 _ (by omega), zero_mul]
  have hcard : ((Finset.antidiagonal ℓ).filter (fun p ↦ p.1 < n d)).card ≤ n d := by
    calc _ ≤ (Finset.range (n d)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p hp q hq h ↦ ?_)
          · simpa using (Finset.mem_filter.1 hp).2
          · have hp' := Finset.mem_antidiagonal.1 (Finset.mem_filter.1 hp).1
            have hq' := Finset.mem_antidiagonal.1 (Finset.mem_filter.1 hq).1
            exact Prod.ext h (by omega)
      _ = n d := Finset.card_range _
  have hle : convolution a b ℓ ≤ n d * (M * M) := by
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ (M * M) fun p _ ↦ ?_).trans ?_
    · exact Nat.mul_le_mul (by have := ha p.1; omega) (by have := hb p.2; omega)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
  have hn : n d ≤ M := by
    have := n_le_k hd
    have : k d < 2 ^ k d := Nat.lt_two_pow_self
    omega
  have : 2 ^ J d = (M + 1) ^ 4 := by
    rw [J_eq_four_mul_k hd, pow_mul', hM]
  rw [this]
  calc convolution a b ℓ ≤ M * (M * M) := hle.trans (Nat.mul_le_mul_right _ hn)
    _ < (M + 1) ^ 4 := by nlinarith

/-- The limbs cover all `d` bits: `d ≤ n k`. -/
theorem le_n_mul_k (hd : 1 ≤ d) : d ≤ n d * k d := by
  have hk := k_pos hd
  have h₁ := Nat.div_add_mod (d + k d - 1) (k d)
  have h₂ := Nat.mod_lt (d + k d - 1) hk
  have h₃ : d + k d - 1 + 1 = d + k d := by omega
  rw [n]
  nlinarith

end MulParams

end ECDLog

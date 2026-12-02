import ECDLog.Mult.Construction
import ECDLog.Mult.Limbs

/-!
# Correctness of the multiplication network

Lemma 6: under the parameter conditions `ECDLog.MulNet.Valid`, the multiplication
network `ECDLog.MulNet.net` encodes `a b = z` parsimoniously through its interface.

The proof follows the paper. Every internal word is forced by the interface: its value is
`ECDLog.MulNet.ival` (`ECDLog.MulNet.wv_eq_ival_of_sat`), computed layer by layer with the
four-step factorization, the convolution theorem and DFT inversion; the carries are remainder and
quotient. Conversely `ECDLog.MulNet.xOf` writes these values into the words, and satisfies the
network when `a b = z` (`ECDLog.MulNet.sat_xOf`), using uniqueness of base-`2^k` digits.
-/

namespace ECDLog

/-- The relation `a b = z` for `d`-bit `a`, `b` and a `2d`-bit `z`. -/
def mulLang (d : ℕ) : Set (Fin d ⊕ Fin d ⊕ Fin (2 * d) → Bool) :=
  {w | ofBits (fun i ↦ w (.inl i)) * ofBits (fun i ↦ w (.inr (.inl i))) =
    ofBits (fun i ↦ w (.inr (.inr i)))}

namespace MulNet

open Finset

/-- The conditions on the parameters used by the correctness proof (Lemma 6). -/
structure Valid (P : Prm) : Prop where
  k_pos : 0 < P.k
  k_le : P.k ≤ P.J + 1
  L₁_pos : 0 < P.L₁
  L₁_le : P.L₁ ≤ P.L₂
  two_le_L₂ : 2 ≤ P.L₂
  n_pos : 0 < P.n
  d_le : P.d ≤ P.n * P.k
  two_n_le : 2 * P.n ≤ P.L
  root : IsPrincipalRoot P.ω P.L
  unit : IsUnit (P.L : P.R)
  conv_lt : ∀ a b : ℕ → ℕ, (∀ i, a i < 2 ^ P.k) → (∀ i, b i < 2 ^ P.k) →
    (∀ i, P.n ≤ i → a i = 0) → (∀ i, P.n ≤ i → b i = 0) → ∀ ℓ, convolution a b ℓ < 2 ^ P.J

/-! ### Intended values -/

section

variable (P : Prm)

/-- The bits of `a`. -/
def aPart (w : Iface P → Bool) : Fin P.d → Bool := fun i ↦ w (.inl i)

/-- The bits of `b`. -/
def bPart (w : Iface P → Bool) : Fin P.d → Bool := fun i ↦ w (.inr (.inl i))

/-- The bits of `z`. -/
def zPart (w : Iface P → Bool) : Fin (2 * P.d) → Bool := fun i ↦ w (.inr (.inr i))

/-- Limb `m` of `a`. -/
def limbA (w : Iface P → Bool) (m : ℕ) : ℕ := limbVal P.k (P.J + 1) P.d m (aPart P w)

/-- Limb `m` of `b`. -/
def limbB (w : Iface P → Bool) (m : ℕ) : ℕ := limbVal P.k (P.J + 1) P.d m (bPart P w)

/-- Limb `m` of `z`. -/
def limbZ (w : Iface P → Bool) (m : ℕ) : ℕ := limbVal P.k (P.J + 1) (2 * P.d) m (zPart P w)

/-- The intended pointwise products `c̃_m = ã_m b̃_m`. -/
def vProd (w : Iface P → Bool) (m : ℕ) : ℕ :=
  if m < P.L then
    (dft P.ω P.L (fun i ↦ (limbA P w i : P.R)) m * dft P.ω P.L (fun i ↦ (limbB P w i : P.R)) m).val
  else 0

/-- The intended inputs of transform `τ`. -/
def src (w : Iface P → Bool) (τ : Fin 3) (m : ℕ) : ℕ :=
  if τ = 0 then limbA P w m else if τ = 1 then limbB P w m else vProd P w m

/-- The intended stage-1 outputs of transform `τ`. -/
def vY (w : Iface P → Bool) (τ : Fin 3) (m : ℕ) : ℕ :=
  if m < P.L then
    (fourStepStage1 (P.root τ) P.L₁ P.L₂ (fun i ↦ (src P w τ i : P.R)) (m / P.L₁) (m % P.L₁)).val
  else 0

/-- The intended outputs of transform `τ`. -/
def vOut (w : Iface P → Bool) (τ : Fin 3) (t : ℕ) : ℕ :=
  if t < P.L then (P.scale τ * dft (P.root τ) P.L (fun i ↦ (src P w τ i : P.R)) t).val else 0

/-- The intended carries `κ_ℓ`. -/
def carries (w : Iface P → Bool) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => (vOut P w 2 ℓ + carries w ℓ) / 2 ^ P.k

/-- The intended carry words: word `m` holds `κ_{m+1}`. -/
def vCarry (w : Iface P → Bool) (m : ℕ) : ℕ :=
  if m < P.L then carries P w (m + 1) else 0

/-- The intended value of every internal word. -/
def ival (w : Iface P → Bool) : Kind → ℕ → ℕ
  | .y τ => vY P w τ
  | .out τ => vOut P w τ
  | .prod => vProd P w
  | .carry => vCarry P w

/-- The assignment with interface `w` and the intended internal words. -/
def xOf (w : Iface P → Bool) : Edge P → Bool :=
  Sum.elim w fun e ↦ toBits (P.J + 1) (ival P w e.1 e.2.1) e.2.2

end

variable {P : Prm} (hP : Valid P) {w : Iface P → Bool} {x : Edge P → Bool}

include hP

theorem Valid.L_pos : 0 < P.L := by
  have := hP.two_n_le
  have := hP.n_pos
  omega

theorem Valid.root_pow (τ : Fin 3) : P.root τ ^ P.L = 1 := by
  have h := hP.root.pow_eq_one
  unfold Prm.root
  split_ifs
  · rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  · exact h

theorem Valid.d_le_L_mul : 2 * P.d ≤ P.L * P.k := by
  have := hP.d_le
  have := Nat.mul_le_mul_right P.k hP.two_n_le
  nlinarith

theorem limbA_eq_zero {m : ℕ} (hm : P.n ≤ m) : limbA P w m = 0 :=
  limbVal_eq_zero (hP.d_le.trans (Nat.mul_le_mul_right _ hm))

theorem limbB_eq_zero {m : ℕ} (hm : P.n ≤ m) : limbB P w m = 0 :=
  limbVal_eq_zero (hP.d_le.trans (Nat.mul_le_mul_right _ hm))

omit hP

theorem cast_val (r : P.R) : ((r.val : ℕ) : P.R) = r :=
  ZMod.natCast_zmod_val r

theorem div_eq_of_carry {c z y B : ℕ} (hB : 0 < B) (hz : z < B) (h : c = z + B * y) :
    c / B = y := by
  rw [h, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hz, zero_add]

theorem dft_congr {A : Type*} [CommRing A] {ω : A} {L : ℕ} {f g : ℕ → A}
    (h : ∀ i < L, f i = g i) (t : ℕ) : dft ω L f t = dft ω L g t :=
  sum_congr rfl fun i hi ↦ by rw [h i (mem_range.1 hi)]

theorem flat_lt {j₂ t₁ : ℕ} (hj₂ : j₂ < P.L₂) (ht₁ : t₁ < P.L₁) : j₂ * P.L₁ + t₁ < P.L := by
  have := Nat.mul_le_mul_right P.L₁ (Nat.succ_le_of_lt hj₂)
  rw [Prm.L]
  nlinarith

theorem vY_flat {τ : Fin 3} {j₂ t₁ : ℕ} (hj₂ : j₂ < P.L₂) (ht₁ : t₁ < P.L₁) :
    vY P w τ (j₂ * P.L₁ + t₁) = (P.root τ ^ (j₂ * t₁) * ∑ j₁ ∈ range P.L₁,
      (P.root τ ^ P.L₂) ^ (j₁ * t₁) * (src P w τ (P.L₂ * j₁ + j₂) : P.R)).val := by
  have hdiv : (j₂ * P.L₁ + t₁) / P.L₁ = j₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht₁, zero_add]
  have hmod : (j₂ * P.L₁ + t₁) % P.L₁ = t₁ := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht₁]
  rw [vY, ite_eq_left (flat_lt hj₂ ht₁), hdiv, hmod]
  rfl

include hP in
theorem vOut_flat {τ : Fin 3} {t₁ t₂ : ℕ} (ht₁ : t₁ < P.L₁) (ht₂ : t₂ < P.L₂) :
    vOut P w τ (t₁ + P.L₁ * t₂) = (P.scale τ * ∑ j₂ ∈ range P.L₂,
      (P.root τ ^ P.L₁) ^ (j₂ * t₂) * (vY P w τ (j₂ * P.L₁ + t₁) : P.R)).val := by
  have ht : t₁ + P.L₁ * t₂ < P.L := by
    have := flat_lt ht₂ ht₁
    rwa [Nat.add_comm, Nat.mul_comm] at this
  rw [vOut, ite_eq_left ht]
  congr 2
  have hroot : P.root τ ^ (P.L₁ * P.L₂) = 1 := hP.root_pow τ
  rw [show P.L = P.L₁ * P.L₂ from rfl, dft_fourStep hroot]
  refine sum_congr rfl fun j₂ hj₂ ↦ ?_
  rw [vY_flat (mem_range.1 hj₂) ht₁, cast_val]
  rfl

/-! ### Reading the interface -/

theorem inv_zero (m : ℕ) : inv P x 0 m = limbA P (x ∘ Sum.inl) m := by
  unfold inv slotVal limbA limbVal aPart inSlot aSlot limbBit
  simp only [Fin.isValue, ↓reduceIte]
  congr 1
  funext b
  split_ifs <;> rfl

theorem inv_one (m : ℕ) : inv P x 1 m = limbB P (x ∘ Sum.inl) m := by
  unfold inv slotVal limbB limbVal bPart inSlot bSlot limbBit
  simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  congr 1
  funext b
  split_ifs <;> rfl

theorem inv_two (m : ℕ) : inv P x 2 m = wv P x .prod m := by
  unfold inv inSlot
  simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ↓reduceIte]
  rfl

theorem zv_eq (m : ℕ) : zv P x m = limbZ P (x ∘ Sum.inl) m := by
  unfold zv slotVal limbZ limbVal zPart zSlot limbBit
  congr 1
  funext b
  split_ifs <;> rfl

theorem wv_of_le {κ : Kind} {m : ℕ} (hm : P.L ≤ m) : wv P x κ m = 0 := by
  have : wSlot P κ m = fun _ ↦ none := by
    funext b
    simp [wSlot, not_lt.2 hm]
  rw [wv, this, slotVal_none]

theorem wv_fin (κ : Kind) (m : Fin P.L) :
    wv P x κ m = ofBits fun b ↦ x (.inr (κ, m, b)) := by
  simp [wv, wSlot, slotVal]

/-! ### The intended values -/

theorem vProd_eq {t : ℕ} (ht : t < P.L) :
    vProd P w t = ((vOut P w 0 t : P.R) * vOut P w 1 t).val := by
  rw [vProd, ite_eq_left ht, vOut, vOut, ite_eq_left ht, ite_eq_left ht, cast_val, cast_val]
  simp [Prm.scale, Prm.root, src]

include hP

theorem vOut_two {t : ℕ} (ht : t < P.L) :
    vOut P w 2 t = convolution (limbA P w) (limbB P w) t := by
  have hA : ∀ j, P.n ≤ j → (limbA P w j : P.R) = 0 := fun j hj ↦ by
    simp [limbA_eq_zero hP hj]
  have hB : ∀ j, P.n ≤ j → (limbB P w j : P.R) = 0 := fun j hj ↦ by
    simp [limbB_eq_zero hP hj]
  have hsrc : ∀ i < P.L, (src P w 2 i : P.R) =
      dft P.ω P.L (convolution (fun i ↦ (limbA P w i : P.R)) fun i ↦ (limbB P w i : P.R)) i := by
    intro i hi
    rw [dft_convolution _ hA hB (by have := hP.two_n_le; omega), src, ite_eq_right (by decide),
      ite_eq_right (by decide), vProd, ite_eq_left hi, cast_val]
  have hc : convolution (fun i ↦ (limbA P w i : P.R)) (fun i ↦ (limbB P w i : P.R)) t =
      ((convolution (limbA P w) (limbB P w) t : ℕ) : P.R) := by
    simp [convolution]
  have hlt := hP.conv_lt (limbA P w) (limbB P w) (fun i ↦ limbVal_lt i) (fun i ↦ limbVal_lt i)
    (fun i hi ↦ limbA_eq_zero hP hi) (fun i hi ↦ limbB_eq_zero hP hi) t
  rw [vOut, ite_eq_left ht, dft_congr hsrc, show P.root 2 = P.ω ^ (P.L - 1) from ite_eq_left rfl,
    hP.root.dft_dft _ ht, show P.scale 2 = (P.L : P.R)⁻¹ from ite_eq_left rfl, ← mul_assoc,
    ZMod.inv_mul_of_unit _ hP.unit, one_mul, hc, ZMod.val_cast_of_lt (by omega)]

theorem vOut_two_lt (t : ℕ) : vOut P w 2 t < 2 ^ P.J := by
  by_cases ht : t < P.L
  · rw [vOut_two hP ht]
    exact hP.conv_lt _ _ (fun i ↦ limbVal_lt i) (fun i ↦ limbVal_lt i)
      (fun i hi ↦ limbA_eq_zero hP hi) (fun i hi ↦ limbB_eq_zero hP hi) t
  · rw [vOut, ite_eq_right ht]
    positivity

theorem two_le_two_pow_k : 2 ≤ 2 ^ P.k :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) hP.k_pos

theorem carries_lt (ℓ : ℕ) : carries P w ℓ < 2 ^ P.J := by
  induction ℓ with
  | zero => simp [carries]
  | succ ℓ ih =>
    rw [carries, Nat.div_lt_iff_lt_mul (by positivity)]
    have := vOut_two_lt hP (w := w) ℓ
    have := two_le_two_pow_k hP
    nlinarith

theorem ival_lt (κ : Kind) (m : ℕ) : ival P w κ m < 2 ^ (P.J + 1) := by
  have hv (r : P.R) : r.val < 2 ^ (P.J + 1) :=
    (ZMod.val_lt r).trans_le (by rw [pow_succ]; have := Nat.one_le_two_pow (n := P.J); omega)
  have h0 : 0 < 2 ^ (P.J + 1) := by positivity
  cases κ with
  | y τ => change vY P w τ m < _; unfold vY; split_ifs; exacts [hv _, h0]
  | out τ => change vOut P w τ m < _; unfold vOut; split_ifs; exacts [hv _, h0]
  | prod => change vProd P w m < _; unfold vProd; split_ifs; exacts [hv _, h0]
  | carry =>
    change vCarry P w m < _
    unfold vCarry
    split_ifs
    · exact (carries_lt hP _).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · exact h0

theorem wv_xOf (κ : Kind) (m : ℕ) : wv P (xOf P w) κ m = ival P w κ m := by
  by_cases hm : m < P.L
  · rw [show m = (⟨m, hm⟩ : Fin P.L).val from rfl, wv_fin]
    exact ofBits_toBits (ival_lt hP κ m)
  · rw [wv_of_le (not_lt.1 hm)]
    cases κ <;> simp [ival, vY, vOut, vProd, vCarry, hm]

/-! ### Forcing -/

/-- The stage outputs of transform `τ` are forced by its inputs. -/
theorem wv_y_out_of_sat (hx : (net P).Sat x) (τ : Fin 3)
    (hsrc : ∀ m, inv P x τ m = src P (x ∘ Sum.inl) τ m) :
    (∀ m, wv P x (.y τ) m = vY P (x ∘ Sum.inl) τ m) ∧
      ∀ t, wv P x (.out τ) t = vOut P (x ∘ Sum.inl) τ t := by
  obtain ⟨h₁, h₂, -, -⟩ := (sat_net_iff hP.L₁_le hP.two_le_L₂).1 hx
  have hy : ∀ m, wv P x (.y τ) m = vY P (x ∘ Sum.inl) τ m := by
    intro m
    by_cases hm : m < P.L
    · have hj : m / P.L₁ < P.L₂ := Nat.div_lt_of_lt_mul (by rwa [Prm.L] at hm)
      have ht : m % P.L₁ < P.L₁ := Nat.mod_lt _ hP.L₁_pos
      have := h₁ τ ⟨m / P.L₁, hj⟩ (m % P.L₁) ht
      simp only [hsrc] at this
      rw [← vY_flat hj ht, Nat.div_add_mod'] at this
      exact this
    · rw [wv_of_le (not_lt.1 hm), vY, ite_eq_right hm]
  refine ⟨hy, fun t ↦ ?_⟩
  by_cases ht : t < P.L
  · have ht₂ : t / P.L₁ < P.L₂ := Nat.div_lt_of_lt_mul (by rwa [Prm.L] at ht)
    have ht₁ : t % P.L₁ < P.L₁ := Nat.mod_lt _ hP.L₁_pos
    have := h₂ τ ⟨t % P.L₁, ht₁⟩ (t / P.L₁) ht₂
    simp only [hy] at this
    rw [← vOut_flat hP ht₁ ht₂, Nat.mod_add_div] at this
    exact this
  · rw [wv_of_le (not_lt.1 ht), vOut, ite_eq_right ht]

/-- **Forcing**: in a satisfying assignment every internal word has its intended value. -/
theorem wv_eq_ival_of_sat (hx : (net P).Sat x) (κ : Kind) (m : ℕ) :
    wv P x κ m = ival P (x ∘ Sum.inl) κ m := by
  obtain ⟨-, -, hPi, hK⟩ := (sat_net_iff hP.L₁_le hP.two_le_L₂).1 hx
  obtain ⟨hy₀, ho₀⟩ := wv_y_out_of_sat hP hx 0 fun m ↦ by rw [inv_zero, src, ite_eq_left rfl]
  obtain ⟨hy₁, ho₁⟩ := wv_y_out_of_sat hP hx 1 fun m ↦ by
    rw [inv_one, src, ite_eq_right (by decide), ite_eq_left rfl]
  have hp : ∀ t, wv P x .prod t = vProd P (x ∘ Sum.inl) t := by
    intro t
    by_cases ht : t < P.L
    · have := hPi ⟨t, ht⟩
      simp only [ho₀, ho₁] at this
      rw [this, vProd_eq ht]
    · rw [wv_of_le (not_lt.1 ht), vProd, ite_eq_right ht]
  obtain ⟨hy₂, ho₂⟩ := wv_y_out_of_sat hP hx 2 fun m ↦ by
    rw [inv_two, hp, src, ite_eq_right (by decide), ite_eq_right (by decide)]
  -- The carries are quotients, by induction.
  have hB : 0 < 2 ^ P.k := by positivity
  have hc : ∀ m, m < P.L → wv P x .carry m = carries P (x ∘ Sum.inl) (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have := (hK ⟨0, hm⟩).1
      simp only [ho₂, zv_eq, ite_true, add_zero] at this
      exact (div_eq_of_carry hB (limbVal_lt 0) this).symm.trans (by simp [carries])
    | succ m ih =>
      intro hm
      have := (hK ⟨m + 1, hm⟩).1
      simp only [ho₂, zv_eq, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
        ih (by omega)] at this
      exact (div_eq_of_carry hB (limbVal_lt _) this).symm
  cases κ with
  | y τ => fin_cases τ; exacts [hy₀ m, hy₁ m, hy₂ m]
  | out τ => fin_cases τ; exacts [ho₀ m, ho₁ m, ho₂ m]
  | prod => exact hp m
  | carry =>
    by_cases hm : m < P.L
    · rw [hc m hm, ival, vCarry, ite_eq_left hm]
    · rw [wv_of_le (not_lt.1 hm), ival, vCarry, ite_eq_right hm]

/-- A satisfying assignment is determined by its interface values. -/
theorem eq_xOf_of_sat (hx : (net P).Sat x) : x = xOf P (x ∘ Sum.inl) := by
  funext e
  rcases e with i | ⟨κ, m, b⟩
  · rfl
  · rw [xOf, Sum.elim_inr, ← wv_eq_ival_of_sat hP hx, wv_fin, toBits_ofBits]

/-! ### Products and carries -/

/-- Evaluating the limb convolution in base `2^k` gives `a b`. -/
theorem sum_conv_eq :
    ∑ ℓ ∈ range P.L, convolution (limbA P w) (limbB P w) ℓ * (2 ^ P.k) ^ ℓ =
      ofBits (aPart P w) * ofBits (bPart P w) := by
  have hdL : P.d ≤ P.L * P.k := by have := hP.d_le_L_mul; omega
  rw [sum_convolution_mul_pow_nat hP.n_pos (fun j hj ↦ limbA_eq_zero hP hj)
    (fun j hj ↦ limbB_eq_zero hP hj) (by have := hP.two_n_le; omega)]
  exact congrArg₂ (· * ·) (sum_limbVal hP.k_le hdL) (sum_limbVal hP.k_le hdL)

theorem sum_limbZ_eq : ∑ ℓ ∈ range P.L, limbZ P w ℓ * (2 ^ P.k) ^ ℓ = ofBits (zPart P w) :=
  sum_limbVal hP.k_le hP.d_le_L_mul

/-- A satisfying assignment has `a b = z` on its interface. -/
theorem mem_mulLang_of_sat (hx : (net P).Sat x) : x ∘ Sum.inl ∈ mulLang P.d := by
  obtain ⟨-, -, -, hK⟩ := (sat_net_iff hP.L₁_le hP.two_le_L₂).1 hx
  have hI := wv_eq_ival_of_sat hP hx
  -- Telescoping the carry equations.
  have htel := sum_add_carry (B := 2 ^ P.k) (n := P.L)
    (f := fun ℓ ↦ convolution (limbA P (x ∘ Sum.inl)) (limbB P (x ∘ Sum.inl)) ℓ)
    (z := limbZ P (x ∘ Sum.inl))
    (c := fun ℓ ↦ if ℓ = 0 then 0 else wv P x .carry (ℓ - 1)) fun ℓ hℓ ↦ by
      have := (hK ⟨ℓ, hℓ⟩).1
      rw [hI (.out 2)] at this
      simp only [ival, vOut_two hP hℓ, zv_eq] at this
      simpa only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using this
  have hL := hP.L_pos
  have hlast := (hK ⟨P.L - 1, by omega⟩).2 (by simp; omega)
  simp only [ite_true, add_zero, show P.L ≠ 0 by omega, ite_false] at htel
  rw [hlast, zero_mul, add_zero, sum_conv_eq hP, sum_limbZ_eq hP] at htel
  exact htel

/-- For `a b = z`, the intended carries satisfy the carry equations, and the last one is `0`. -/
theorem carries_spec (hw : w ∈ mulLang P.d) :
    (∀ ℓ < P.L, vOut P w 2 ℓ + carries P w ℓ = limbZ P w ℓ + 2 ^ P.k * carries P w (ℓ + 1)) ∧
      carries P w P.L = 0 := by
  have hB : 0 < 2 ^ P.k := by positivity
  set r := fun ℓ ↦ (vOut P w 2 ℓ + carries P w ℓ) % 2 ^ P.k
  have hrel (ℓ : ℕ) : vOut P w 2 ℓ + carries P w ℓ = r ℓ + 2 ^ P.k * carries P w (ℓ + 1) :=
    (Nat.mod_add_div _ _).symm
  have htel := sum_add_carry (B := 2 ^ P.k) (n := P.L) (f := vOut P w 2) (z := r)
    (c := carries P w) fun ℓ _ ↦ hrel ℓ
  have hsum : ∑ ℓ ∈ range P.L, vOut P w 2 ℓ * (2 ^ P.k) ^ ℓ =
      ∑ ℓ ∈ range P.L, limbZ P w ℓ * (2 ^ P.k) ^ ℓ := by
    rw [sum_congr rfl fun ℓ hℓ ↦ by rw [vOut_two hP (mem_range.1 hℓ)], sum_conv_eq hP,
      sum_limbZ_eq hP]
    exact hw
  rw [hsum, carries, add_zero] at htel
  have hZ := sum_digits_lt (B := 2 ^ P.k) (m := P.L) (u := limbZ P w) fun ℓ _ ↦ limbVal_lt ℓ
  -- The last carry vanishes, and then the digits agree.
  have hlast : carries P w P.L = 0 := by
    by_contra h
    have : (2 ^ P.k) ^ P.L ≤ carries P w P.L * (2 ^ P.k) ^ P.L :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  rw [hlast, zero_mul, add_zero] at htel
  have hdig := eq_of_sum_digits_eq (fun ℓ _ ↦ limbVal_lt ℓ) (fun ℓ _ ↦ Nat.mod_lt _ hB) htel
  exact ⟨fun ℓ hℓ ↦ by rw [hrel ℓ]; exact congrArg (· + _) (hdig ℓ hℓ).symm, hlast⟩

/-- **Completeness**: for `a b = z`, the intended assignment satisfies the network. -/
theorem sat_xOf (hw : w ∈ mulLang P.d) : (net P).Sat (xOf P w) := by
  have hwv := wv_xOf hP (w := w)
  have hin0 (m : ℕ) : inv P (xOf P w) 0 m = src P w 0 m := by
    rw [inv_zero, src, ite_eq_left rfl]
    rfl
  have hin1 (m : ℕ) : inv P (xOf P w) 1 m = src P w 1 m := by
    rw [inv_one, src, ite_eq_right (by decide), ite_eq_left rfl]
    rfl
  have hin2 (m : ℕ) : inv P (xOf P w) 2 m = src P w 2 m := by
    rw [inv_two, hwv, src, ite_eq_right (by decide), ite_eq_right (by decide)]
    rfl
  have hin : ∀ τ m, inv P (xOf P w) τ m = src P w τ m := by
    intro τ m
    fin_cases τ
    exacts [hin0 m, hin1 m, hin2 m]
  obtain ⟨hcar, hlast⟩ := carries_spec hP hw
  rw [sat_net_iff hP.L₁_le hP.two_le_L₂]
  refine ⟨fun τ j₂ t₁ ht₁ ↦ ?_, fun τ t₁ t₂ ht₂ ↦ ?_, fun t ↦ ?_, fun ℓ ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rw [hwv, ival, vY_flat j₂.2 ht₁]
    simp only [hin]
  · rw [hwv, ival, vOut_flat hP t₁.2 ht₂]
    simp only [hwv, ival]
  · rw [hwv, hwv, hwv]
    exact vProd_eq t.2
  · have hC : (if ℓ.val = 0 then 0 else wv P (xOf P w) .carry (ℓ.val - 1)) = carries P w ℓ := by
      split_ifs with h0
      · rw [h0, carries]
      · rw [hwv, ival, vCarry, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]
    rw [hC, hwv, hwv, ival, ival, vCarry, ite_eq_left ℓ.2, zv_eq]
    exact hcar ℓ ℓ.2
  · rw [hwv, ival, vCarry, ite_eq_left ℓ.2, h, hlast]

/-- **Lemma 6** (Correctness): the network encodes `a b = z` parsimoniously. -/
theorem encodesParsimoniously :
    (net P).EncodesParsimoniously Function.Embedding.inl (mulLang P.d) := by
  refine ⟨⟨fun w ↦ ⟨fun hw ↦ ⟨xOf P w, sat_xOf hP hw, rfl⟩, ?_⟩⟩, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_mulLang_of_sat hP hx
  · intro x hx x' hx' h
    rw [eq_xOf_of_sat hP hx, eq_xOf_of_sat hP hx']
    exact congrArg (xOf P) h

end MulNet

end ECDLog

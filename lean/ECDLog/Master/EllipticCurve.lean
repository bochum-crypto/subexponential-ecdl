import ECDLog.EC.PointAdd
import ECDLog.Master.Theorem

/-!
# The master theorem for elliptic curves

Corollary 2 of the paper, without its running time: the algorithm of the master
theorem (`ECDLog.Master.dlog_spec`) on the group `E(𝔽_p)` of an elliptic curve in short
Weierstrass form, for any point `P` of order `r`.

A point is a word of `2b + 1` bits (`ECDLog.EC.pointWord`): the identity bit and the two `b`-bit
coordinates of `ECDLog.EC.pointBits`, numbered `0, …, 2b`. The paper represents a point by three
canonical words instead; the master theorem only uses that the representation is injective
(`ECDLog.EC.pointWord_injective`). Point addition is
`ECDLog.EC.addLang_hasParsimoniousEncoding` with this numbering
(`ECDLog.EC.groupOpLang_pointWord_hasEncoding`): `O(b)` edges and degree `O(b^(3/4))`.

## Main results

* `ECDLog.EC.groupOpLang_pointWord_hasEncoding`: the group-operation language of `E(𝔽_p)`.
* `ECDLog.EC.dlog_spec`: the master theorem on `E(𝔽_p)`.
-/

namespace ECDLog.EC

open Master

/-- The interface positions of one point, numbered `0, …, 2b`: the identity bit first, then the
bits of `x`, then the bits of `y`. -/
def ptIdxEquiv (b : ℕ) : PtIdx b ≃ Fin (2 * b + 1) :=
  ((Equiv.sumCongr finOneEquiv.symm finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by omega))

/-- The interface of the group-operation language with the positions of each point numbered. -/
def pointIfaceEquiv (b : ℕ) : Fin 3 × Fin (2 * b + 1) ≃ Fin 3 × PtIdx b :=
  (Equiv.refl _).prodCongr (ptIdxEquiv b).symm

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))

/-- A point as a word of `2b + 1` bits: `pointBits` with its positions numbered. -/
def pointWord (b : ℕ) (P : Points W) : Fin (2 * b + 1) → Bool :=
  pointBits W b P ∘ (ptIdxEquiv b).symm

theorem pointWord_injective {b : ℕ} (hp : p ≤ 2 ^ b) : Function.Injective (pointWord W b) :=
  fun P Q h ↦ pointBits_injective W hp <| funext fun k ↦ by
    simpa [pointWord] using congrFun h (ptIdxEquiv b k)

/-- The group-operation language of `E(𝔽_p)` is `addLang` with the positions numbered. -/
theorem groupOpLang_pointWord (b : ℕ) :
    groupOpLang (pointWord W b) = {w | w ∘ (pointIfaceEquiv b).symm ∈ addLang W b} := by
  ext w
  simp only [groupOpLang, addLang, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, rfl⟩
    exact ⟨A, B, funext fun ⟨t, k⟩ ↦ by simp [pointWord, pointsBits, pointIfaceEquiv]⟩
  · rintro ⟨A, B, hw⟩
    refine ⟨A, B, funext fun ⟨t, i⟩ ↦ ?_⟩
    simpa [pointWord, pointsBits, pointIfaceEquiv] using congrFun hw (t, (ptIdxEquiv b).symm i)

/-- Point addition on `(2b + 1)`-bit words: point addition has an encoding with `O(b)`
edges and degree `O(b^(3/4))`. -/
theorem groupOpLang_pointWord_hasEncoding :
    ∃ C : ℝ, ∀ (p b : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsShortNF]
      [W.IsElliptic], 3 < p → p < 2 ^ b →
      HasEncoding (groupOpLang (pointWord W b)) (C * (b + 1))
        (C * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC⟩ := addLang_hasParsimoniousEncoding
  refine ⟨C, fun p b _ W _ _ hp hpb ↦ ?_⟩
  obtain ⟨Γ, hs, hδ⟩ := (hC p b W hp hpb).hasEncoding
  rw [groupOpLang_pointWord]
  exact ⟨⟨Γ.net, (pointIfaceEquiv b).toEmbedding.trans Γ.ι, Γ.encodes.reindex _⟩, hs, hδ⟩

/-- The constant of `groupOpLang_pointWord_hasEncoding`. -/
noncomputable def addConst : ℝ :=
  groupOpLang_pointWord_hasEncoding.choose

/-- The constant `C` such that every network the algorithm builds on `E(𝔽_p)` has degree at most
`⌈C (b + 1)^{3/4}⌉`: point addition (`addConst`) and the factor-base tests (`hashConst`). -/
noncomputable def degreeConst : ℝ :=
  max addConst (3 * hashConst)

variable [W.IsShortNF] [W.IsElliptic] {b : ℕ}

/-- The encoding of point addition that the algorithm uses, chosen once by
`groupOpLang_pointWord_hasEncoding`. -/
noncomputable def addEncoding (hp : 3 < p) (hpb : p < 2 ^ b) :
    Encoding (Fin 3 × Fin (2 * b + 1)) (groupOpLang (pointWord W b)) :=
  (groupOpLang_pointWord_hasEncoding.choose_spec p b W hp hpb).choose

theorem addEncoding_numEdges_le (hp : 3 < p) (hpb : p < 2 ^ b) :
    ((addEncoding W hp hpb).net.numEdges : ℝ) ≤ addConst * (b + 1) :=
  (groupOpLang_pointWord_hasEncoding.choose_spec p b W hp hpb).choose_spec.1

theorem addEncoding_degree_le (hp : 3 < p) (hpb : p < 2 ^ b) :
    ((addEncoding W hp hpb).net.degree : ℝ) ≤ addConst * ((b : ℝ) + 1) ^ (3 / 4 : ℝ) :=
  (groupOpLang_pointWord_hasEncoding.choose_spec p b W hp hpb).choose_spec.2

/-- Corollary 2 (Elliptic curves) without its running time. Let `E(𝔽_p)` have `n` points, `p > 3`
and `p < 2^b`, and let `P` have order `r`. Points are words of `ℓ = 2b + 1` bits, and the hash
modulus `h` is a prime with `ℓ + 1` bits. For a contraction solver whose degree bound `D` is
monotone with `D(3ℓ) ≥ ⌈C (b + 1)^{3/4}⌉` (`C = EC.degreeConst`, as in the paper's
`D(s) ≥ c₀ s^{3/4}`), the algorithm with `t` trials never returns a wrong logarithm, fails on at
most a `(1 - φ(r)/(10r))^t` fraction of the coins, makes at most `t B (m ℓ + 1)` solver calls,
and passes the solver only admissible networks with `O(m b)` edges. -/
theorem dlog_spec [Fintype (Points W)] {m h r : ℕ} [NeZero r] [Fact h.Prime]
    [Fact (ModulusFits (2 * b + 1) h)]
    (hp : 3 < p) (hpb : p < 2 ^ b) {D : ℕ → ℕ} (S : ContractionSolver D)
    (hsolver : SolverCovers D (3 * (2 * b + 1)) ⌈degreeConst * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)⌉₊)
    (hm : 2 ≤ m) (t : ℕ) :
    let n := Fintype.card (Points W)
    IsDlogSolver (fun P Q ↦ dlogProg (m := m) (h := h) (r := r)
        (pointWord_injective W hpb.le) (addEncoding W hp hpb) P Q n t) S
      (failureBound r t) (trialQueryBound (2 * b + 1) m h n t)
      (decompEdgeBound (2 * b + 1) m (addConst * (b + 1)) (hashConst * (2 * b + 3))) := by
  intro n
  have hE : 3 * (2 * b + 1) ≤ (addEncoding W hp hpb).net.numEdges := by
    simpa using (addEncoding W hp hpb).net.natCard_le_numEdges (addEncoding W hp hpb).ι
  have hy : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
  have hpow : (0 : ℝ) ≤ ((b : ℝ) + 1) ^ (3 / 4 : ℝ) := by positivity
  have hΓ : (addEncoding W hp hpb).net.degree ≤
      ⌈degreeConst * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)⌉₊ := by
    have hC : addConst ≤ degreeConst := le_max_left _ _
    have h := (addEncoding_degree_le W hp hpb).trans (mul_le_mul_of_nonneg_right hC hpow)
    exact_mod_cast h.trans (Nat.le_ceil _)
  have hfb : factorBaseDegree (2 * b + 1) ≤ ⌈degreeConst * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)⌉₊ := by
    refine Nat.ceil_mono ?_
    have h3 : ((2 * b + 1 : ℕ) : ℝ) + 2 ≤ 3 * ((b : ℝ) + 1) := by
      push_cast
      linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have hrp : (((2 * b + 1 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ) ≤ 3 * ((b : ℝ) + 1) ^ (3 / 4 : ℝ) :=
      calc (((2 * b + 1 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ)
          ≤ (3 * ((b : ℝ) + 1)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h3 (by norm_num)
        _ = (3 : ℝ) ^ (3 / 4 : ℝ) * ((b : ℝ) + 1) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hy
        _ ≤ 3 * ((b : ℝ) + 1) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hpow
          calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
    have hC : 3 * hashConst ≤ degreeConst := le_max_right _ _
    have hH : (0 : ℝ) ≤ hashConst := by linarith [three_le_hashConst]
    calc hashConst * (((2 * b + 1 : ℕ) : ℝ) + 2) ^ (3 / 4 : ℝ)
        ≤ hashConst * (3 * ((b : ℝ) + 1) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hrp hH
      _ = 3 * hashConst * ((b : ℝ) + 1) ^ (3 / 4 : ℝ) := by ring
      _ ≤ degreeConst * ((b : ℝ) + 1) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hC hpow
  obtain ⟨hsound, hfail, hcount, hquery⟩ :=
    Master.dlog_spec (r := r) (h := h) (m := m) (pointWord_injective W hpb.le)
      (addEncoding W hp hpb) S
      ⟨hsolver.monotone, (max_le hΓ hfb).trans
        (hsolver.degree_le.trans (hsolver.monotone hE))⟩ hm t
  refine ⟨@hsound, @hfail, hcount, fun P Q coins o X hX ↦ ?_⟩
  obtain ⟨hadm, hedges⟩ := hquery P Q coins o X hX
  refine ⟨hadm, hedges.trans ?_⟩
  have hΓ := mul_le_mul_of_nonneg_left (addEncoding_numEdges_le W hp hpb)
    (Nat.cast_nonneg (α := ℝ) m)
  unfold decompEdgeBound factorBaseEdges at hedges ⊢
  push_cast at hedges ⊢
  nlinarith [hΓ]

end ECDLog.EC

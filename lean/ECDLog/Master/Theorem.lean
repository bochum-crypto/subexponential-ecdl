import ECDLog.Master.TrialSuccess
import Mathlib.Data.Nat.Totient

/-!
# The master theorem

Theorem 2 of the paper without its running time (`ECDLog.Master.dlog_spec`): `t`
independent trials fail together on at most a `(1 - φ(r)/(10 r))^t` fraction of the coins, and the
algorithm never returns a wrong logarithm, makes at most `t B (m ℓ + 1)` solver calls, and passes
the solver only admissible networks with `O(m (s + ℓ))` edges, where `s` is the number of edges of
the encoding of the group operation.

## Main definitions

* `ECDLog.Master.IsDlogSolver`: what the theorem asserts about an algorithm and a solver:
  soundness, a failure bound, and bounds on the number and the size of the solver calls.
* `ECDLog.Master.SolverCovers`: the solver's degree bound is monotone and covers the networks
  the algorithm builds (the paper's `D(s) ≥ c₀ s^{3/4}`).
* `ECDLog.Master.failureBound`, `ECDLog.Master.trialQueryBound`,
  `ECDLog.Master.decompEdgeBound`: the three bounds of the theorem.

## Main results

* `ECDLog.Master.card_dlog_failure`: the coins on which all `t` trials fail are the `t`-th power
  of those on which one trial fails.
* `ECDLog.Master.dlog_spec_of_trial_success`: a success bound for one trial gives soundness, the
  failure bound and the call bound.
* `ECDLog.Master.dlog_spec`: Theorem 2 without its running time.
-/

namespace ECDLog.Master

/-- A discrete-log algorithm takes a base, a target, and coins, and can query contraction. -/
abbrev DlogSolver (G Ω : Type) (r : ℕ) :=
  G → G → Ω → OracleProg BTN.{0, 0} Bool (Option (ZMod r))

/-- Correctness on valid inputs and resource bounds for every oracle transcript. -/
structure IsDlogSolver {G Ω : Type} [AddCommGroup G] [Finite Ω] {r : ℕ} {D : ℕ → ℕ}
    (solver : DlogSolver G Ω r) (S : ContractionSolver D)
    (failure : ℝ) (maxQueries : ℕ) (maxEdges : ℝ) : Prop where
  sound : ∀ {P Q : G} {ξ : ZMod r}, addOrderOf P = r → Q = ξ.val • P →
    ∀ coins x, (solver P Q coins).run S.decide = some x → x = ξ
  failure_le : ∀ {P Q : G} {ξ : ZMod r}, addOrderOf P = r → Q = ξ.val • P →
    (Nat.card {coins // (solver P Q coins).run S.decide = none} : ℝ) ≤ failure * Nat.card Ω
  queries_le : ∀ P Q coins o, ((solver P Q coins).queries o).length ≤ maxQueries
  query_spec : ∀ P Q coins o, ∀ X ∈ (solver P Q coins).queries o,
    X.Admissible D ∧ (X.numEdges : ℝ) ≤ maxEdges

/-- The solver supports the required degree at the given size and at all larger sizes. -/
structure SolverCovers (D : ℕ → ℕ) (edges degree : ℕ) : Prop where
  monotone : Monotone D
  degree_le : degree ≤ D edges

/-- The upper bound on the fraction of coins on which all `t` trials fail. -/
noncomputable def failureBound (r t : ℕ) : ℝ :=
  (1 - (Nat.totient r : ℝ) / (10 * r)) ^ t

/-- Total contraction query bound for `t` trials. -/
noncomputable def trialQueryBound (ℓ m h n t : ℕ) : ℕ :=
  t * budget n m h * (m * ℓ + 1)

/-- Solver-query edge bound for at least two summands. -/
def decompEdgeBound (ℓ m : ℕ) (operationEdges hashEdges : ℝ) : ℝ :=
  20 * m * (operationEdges + hashEdges + ℓ)

end ECDLog.Master

/-! ## Failure bounds for repeated master theorem trials -/

namespace ECDLog.Master

variable {G : Type} [AddCommGroup G] {ℓ m h r : ℕ} [Fact (ModulusFits ℓ h)]
  {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep) (Γ : Encoding _ (groupOpLang rep))

/-- In the trial branch, a run fails exactly when every trial fails. -/
theorem dlog_eq_none_iff [NeZero r] {D : ℕ → ℕ} (S : ContractionSolver D) (P Q : G)
    {n t : ℕ} (hL : L₀ n m ≤ n) (coins : Fin t → Coins m h r (budget n m h)) :
    dlog hrep Γ S P Q n t coins = none ↔
      ∀ i, (trialNet hrep Γ P Q n (coins i)).run S.decide = none := by
  have firstSome_eq_none_iff (ps : List (OracleProg BTN Bool (Option (ZMod r)))) :
      (firstSome ps).run S.decide = none ↔ ∀ p ∈ ps, p.run S.decide = none := by
    induction ps with
    | nil => simp [firstSome]
    | cons p ps ih =>
      simp only [firstSome, OracleProg.bind_eq_bind, OracleProg.run_bind, List.forall_mem_cons]
      cases p.run S.decide <;> simp [ih]
  simp only [dlog, dlogProg, not_lt_of_ge hL, ite_false, firstSome_eq_none_iff]
  constructor
  · intro hf i
    exact hf _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  · intro hf p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hf i

/-- The number of failing coin vectors is the number of failing single-trial coins to the
power `t`. -/
theorem card_dlog_failure [NeZero r] [NeZero h] {D : ℕ → ℕ} (S : ContractionSolver D) (P Q : G)
    {n : ℕ} (hL : L₀ n m ≤ n) (t : ℕ) :
    Nat.card {coins : Fin t → Coins m h r (budget n m h) // dlog hrep Γ S P Q n t coins = none} =
      Nat.card {ω : Coins m h r (budget n m h) //
        (trialNet hrep Γ P Q n ω).run S.decide = none} ^ t := by
  let Failure := {ω : Coins m h r (budget n m h) // (trialNet hrep Γ P Q n ω).run S.decide = none}
  let e : {coins : Fin t → Coins m h r (budget n m h) //
      dlog hrep Γ S P Q n t coins = none} ≃ (Fin t → Failure) :=
    { toFun := fun coins i ↦ ⟨coins.val i, (dlog_eq_none_iff hrep Γ S P Q hL coins.val).1 coins.2 i⟩
      invFun := fun coins ↦ ⟨fun i ↦ (coins i).val,
        (dlog_eq_none_iff hrep Γ S P Q hL _).2 fun i ↦ (coins i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- Lift a one-trial failure bound to the full algorithm, including the small-group branch. -/
theorem dlog_failure_le [NeZero r] [NeZero h] {D : ℕ → ℕ} (S : ContractionSolver D)
    {P Q : G} {ξ : ZMod r} (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (n t : ℕ) {failure : ℝ} (hf : 0 ≤ failure)
    (htrial : L₀ n m ≤ n →
      (Nat.card {ω : Coins m h r (budget n m h) //
        (trialNet hrep Γ P Q n ω).run S.decide = none} : ℝ) ≤
          failure * Nat.card (Coins m h r (budget n m h))) :
    (Nat.card {coins : Fin t → Coins m h r (budget n m h) //
        dlog hrep Γ S P Q n t coins = none} : ℝ) ≤
      failure ^ t * Nat.card (Fin t → Coins m h r (budget n m h)) := by
  by_cases hsmall : (n : ℝ) < L₀ n m
  · have : IsEmpty {coins : Fin t → Coins m h r (budget n m h) //
        dlog hrep Γ S P Q n t coins = none} :=
      ⟨fun ⟨coins, hc⟩ ↦ by
        rw [dlog_of_small_group hrep Γ S hP hQ hsmall coins] at hc
        cases hc⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  · have hL := le_of_not_gt hsmall
    rw [card_dlog_failure hrep Γ S P Q hL, Nat.card_fun, Nat.card_fin, Nat.cast_pow,
      Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (htrial hL) _

/-- A one-trial success estimate for the abstract oracle gives the three guarantees of the
bounded master reduction for any admissible solver. -/
theorem dlog_spec_of_trial_success [NeZero r] [NeZero h] {D : ℕ → ℕ} (S : ContractionSolver D)
    (hD : Monotone D) (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges)
    (hsize : 2 ≤ m * ℓ)
    {P Q : G} {ξ : ZMod r} (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (n t : ℕ)
    (hsuccess : L₀ n m ≤ n →
      (Nat.totient r : ℝ) / (10 * r) * Nat.card (Coins m h r (budget n m h)) ≤
        Nat.card {ω : Coins m h r (budget n m h) //
          (trial P Q (relationCount n m h) (List.ofFn ω.2)).run
            ((DecompOracle.ofSolver hrep Γ S hD hdegree hsize :
              DecompOracle rep m h (threshold n m h)).dec ω.1) = some ξ}) :
    (∀ (coins : Fin t → Coins m h r (budget n m h)) x,
      dlog hrep Γ S P Q n t coins = some x → x = ξ) ∧
    (Nat.card {coins : Fin t → Coins m h r (budget n m h) //
        dlog hrep Γ S P Q n t coins = none} : ℝ) ≤
      (1 - (Nat.totient r : ℝ) / (10 * r)) ^ t *
        Nat.card (Fin t → Coins m h r (budget n m h)) ∧
    ∀ (coins : Fin t → Coins m h r (budget n m h)) o,
      ((dlogProg hrep Γ P Q n t coins).queries o).length ≤
      t * budget n m h * (m * ℓ + 1) := by
  classical
  refine ⟨fun coins x ↦ dlog_sound hrep Γ S hD hdegree hsize hP hQ n t coins,
    ?_, fun coins o ↦ dlogProg_queries_le hrep Γ P Q n t coins o⟩
  apply dlog_failure_le hrep Γ S hP hQ n t
  · have htot : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
    apply sub_nonneg.2
    apply (div_le_iff₀ (by positivity)).2
    linarith
  · intro hL
    let Ω := Coins m h r (budget n m h)
    let p (ω : Ω) := (trialNet hrep Γ P Q n ω).run S.decide = none
    let q (ω : Ω) := (trialNet hrep Γ P Q n ω).run S.decide = some ξ
    have hq : (Nat.totient r : ℝ) / (10 * r) * Nat.card Ω ≤ Nat.card {ω // q ω} := by
      simpa only [q, trialNet, OracleProg.run_subst, DecompOracle.ofSolver] using hsuccess hL
    have hcomp : Fintype.card {ω // ¬p ω} + Fintype.card {ω // p ω} = Fintype.card Ω := by
      rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le p)]
    have hle : Fintype.card {ω // q ω} ≤ Fintype.card {ω // ¬p ω} := by
      apply Fintype.card_subtype_mono
      intro ω hq hp
      have heq := hq.symm.trans hp
      cases heq
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hq ⊢
    have hcomp' : (Fintype.card {ω // ¬p ω} : ℝ) + Fintype.card {ω // p ω} =
        Fintype.card Ω := by exact_mod_cast hcomp
    have hle' : (Fintype.card {ω // q ω} : ℝ) ≤ Fintype.card {ω // ¬p ω} := by
      exact_mod_cast hle
    change (Fintype.card {ω // p ω} : ℝ) ≤ _ * Fintype.card Ω
    linarith

end ECDLog.Master

/-! ## The master theorem -/

namespace ECDLog.Master

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {ℓ m h r : ℕ}

/-- The bounded master theorem for an arbitrary admissible contraction solver. The modulus `h`
has `ℓ + 1` bits, so the factor-base tests have degree `O(ℓ^(3/4))`. The four parts: the
algorithm never returns a wrong logarithm, it fails on few coins, it makes at most
`t B (m ℓ + 1)` solver calls, and every network passed to the solver is admissible with
`O(m (|E(Γ)| + ℓ))` edges. -/
theorem dlog_spec [NeZero r] [Fact h.Prime] [Fact (ModulusFits ℓ h)] {rep : G → Fin ℓ → Bool}
    (hrep : Function.Injective rep) (Γ : Encoding _ (groupOpLang rep))
    {D : ℕ → ℕ} (S : ContractionSolver D)
    (hsolver : SolverCovers D Γ.net.numEdges (max Γ.net.degree (factorBaseDegree ℓ)))
    (hm : 2 ≤ m) (t : ℕ) :
    let n := Fintype.card G
    IsDlogSolver (fun P Q ↦ dlogProg (m := m) (h := h) (r := r) hrep Γ P Q n t) S
      (failureBound r t) (trialQueryBound ℓ m h n t)
      (decompEdgeBound ℓ m Γ.net.numEdges (factorBaseEdges ℓ)) := by
  intro n
  have hfit : ModulusFits ℓ h := Fact.out
  have hℓ : 0 < ℓ := by
    by_contra! hzero
    have hlt := hfit.2.2
    rw [Nat.eq_zero_of_le_zero hzero] at hlt
    exact (not_lt_of_ge hfit.1) hlt
  have hsize : 2 ≤ m * ℓ := hm.trans (Nat.le_mul_of_pos_right m hℓ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q ξ hP hQ coins x
    exact dlog_sound hrep Γ S hsolver.monotone hsolver.degree_le hsize hP hQ n t coins
  · intro P Q ξ hP hQ
    exact (dlog_spec_of_trial_success hrep Γ S hsolver.monotone hsolver.degree_le hsize hP hQ
      n t fun hL ↦ trial_success hrep hfit.2.1 hm rfl hL hP hQ
        (DecompOracle.ofSolver hrep Γ S hsolver.monotone hsolver.degree_le hsize)).2.1
  · intro P Q coins o
    exact dlogProg_queries_le hrep Γ P Q n t coins o
  · intro P Q coins o X hX
    obtain ⟨hadm, hedges⟩ :=
      dlogProg_query_spec hrep Γ hsolver.monotone hsolver.degree_le hsize P Q n t coins o hX
    refine ⟨hadm, hedges.trans ?_⟩
    rw [decompEdgeBound]
    have hhash : 3 * (ℓ : ℝ) ≤ factorBaseEdges ℓ := three_mul_le_factorBaseEdges ℓ
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hℓ' : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hℓ',
      mul_nonneg hm₀ (sub_nonneg.mpr hhash),
      mul_nonneg hm₀ (Nat.cast_nonneg (α := ℝ) Γ.net.numEdges)]

end ECDLog.Master

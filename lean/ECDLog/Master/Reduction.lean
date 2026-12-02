import ECDLog.Master.DecompSearch
import ECDLog.Master.Algorithm
import ECDLog.Master.TrialCorrectness

/-!
# The master reduction as a program over contraction queries

The algorithm of Theorem 2 (Master theorem) over solver queries (Section 5.1.3 and Figure 7 of the
paper): the trial of `ECDLog.Master.trial` with every decomposition query answered by the
contraction search `ECDLog.Master.decProg`, repeated `t` times, and the brute force for small
groups.

## Main definitions

* `ECDLog.Master.Coins`: the coins of one trial, a seed and `B` pairs of target coefficients.
* `ECDLog.Master.trialNet`: one trial over solver queries.
* `ECDLog.Master.bruteForce`: try all residues, for `L₀ > n`.
* `ECDLog.Master.dlogProg`, `ECDLog.Master.dlog`: the algorithm as a program over solver
  queries, and its result with a given solver.

## Main results

* `ECDLog.Master.trialNet_queries_le`, `ECDLog.Master.dlogProg_queries_le`: at most
  `B (m ℓ + 1)` solver calls per trial, for every oracle.
* `ECDLog.Master.trialNet_query_spec`, `ECDLog.Master.dlogProg_query_spec`: every query is
  admissible and has at most the edges of the decomposition network of Lemma 11.
* `ECDLog.Master.dlog_sound`: the algorithm never returns a wrong logarithm.
-/

namespace ECDLog.Master

variable {G : Type} [AddCommGroup G] {ℓ m h r : ℕ} [Fact (ModulusFits ℓ h)]
  {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep) (Γ : Encoding _ (groupOpLang rep))

/-- The seed and target coefficients sampled before a trial. -/
abbrev Coins (m h r B : ℕ) := Seed m h × (Fin B → ZMod r × ZMod r)

/-- Try programs in order and stop at the first successful result. -/
def firstSome {Q A X : Type*} : List (OracleProg Q A (Option X)) → OracleProg Q A (Option X)
  | [] => return none
  | p :: ps => do
    match ← p with
    | some x => return some x
    | none => firstSome ps

/-- A trial with the contraction implementation substituted for decomposition requests. -/
noncomputable def trialNet (P Q : G) (n : ℕ) (ω : Coins m h r (budget n m h)) :
    OracleProg BTN Bool (Option (ZMod r)) :=
  (trial P Q (relationCount n m h) (List.ofFn ω.2)).subst
    (decProg hrep Γ ω.1 (threshold n m h))

/-- For a small group, check the residues in order using the group law. -/
noncomputable def bruteForce (P Q : G) (r : ℕ) : Option (ZMod r) :=
  open Classical in do
  let j ← (List.range r).find? (fun j : ℕ ↦ decide (j • P = Q))
  return (j : ZMod r)

/-- Solve a small instance directly, or run the supplied trials in order until one succeeds. -/
noncomputable def dlogProg (P Q : G) (n t : ℕ) (coins : Fin t → Coins m h r (budget n m h)) :
    OracleProg BTN Bool (Option (ZMod r)) := do
  if (n : ℝ) < L₀ n m then
    return bruteForce P Q r
  else
    firstSome (List.ofFn fun j ↦ trialNet hrep Γ P Q n (coins j))

/-- Run the reduction with a particular contraction solver. -/
noncomputable def dlog {D : ℕ → ℕ} (S : ContractionSolver D) (P Q : G) (n t : ℕ)
    (coins : Fin t → Coins m h r (budget n m h)) : Option (ZMod r) :=
  (dlogProg hrep Γ P Q n t coins).run S.decide

theorem firstSome_queries_le {Q A X : Type*} (o : Q → A)
    (ps : List (OracleProg Q A (Option X))) (b : ℕ)
    (hb : ∀ p ∈ ps, (p.queries o).length ≤ b) :
    ((firstSome ps).queries o).length ≤ ps.length * b := by
  induction ps with
  | nil => simp [firstSome]
  | cons p ps ih =>
    have hp := hb p (by simp)
    have hs := ih (fun q hq ↦ hb q (List.mem_cons_of_mem _ hq))
    simp only [firstSome, OracleProg.bind_eq_bind, OracleProg.queries_bind, List.length_append,
      List.length_cons, Nat.succ_mul]
    cases hr : p.run o with
    | none => simpa [hr, Nat.add_comm] using Nat.add_le_add hp hs
    | some x => simpa [hr] using hp.trans (Nat.le_add_left b (ps.length * b))

/-- Every query of `firstSome ps` is a query of one of the programs `ps`. -/
theorem mem_firstSome_queries {Q A X : Type*} (o : Q → A)
    (ps : List (OracleProg Q A (Option X))) {q : Q} (hq : q ∈ (firstSome ps).queries o) :
    ∃ p ∈ ps, q ∈ p.queries o := by
  induction ps with
  | nil => simp [firstSome] at hq
  | cons p ps ih =>
    simp only [firstSome, OracleProg.bind_eq_bind, OracleProg.queries_bind, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨p, by simp, hq⟩
    · cases hr : p.run o with
      | none =>
        obtain ⟨p', hp', hq'⟩ := ih (by simpa [hr] using hq)
        exact ⟨p', List.mem_cons_of_mem _ hp', hq'⟩
      | some x => simp [hr] at hq

private theorem firstSome_sound {Q A X : Type*} (o : Q → A) (x y : X)
    (ps : List (OracleProg Q A (Option X)))
    (h : ∀ p ∈ ps, p.run o = some x → x = y) (hx : (firstSome ps).run o = some x) :
    x = y := by
  induction ps with
  | nil => simp [firstSome] at hx
  | cons p ps ih =>
    simp only [firstSome, OracleProg.bind_eq_bind, OracleProg.run_bind] at hx
    cases hr : p.run o with
    | none => exact ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) (by simpa [hr] using hx)
    | some a =>
      have ha : a = x := by simpa [hr] using hx
      exact h p (by simp) (ha ▸ hr)

theorem trialNet_queries_le (P Q : G) (n : ℕ) (o : BTN → Bool)
    (ω : Coins m h r (budget n m h)) :
    ((trialNet hrep Γ P Q n ω).queries o).length ≤ budget n m h * (m * ℓ + 1) := by
  unfold trialNet
  let f := decProg hrep Γ ω.1 (threshold n m h)
  apply (OracleProg.length_queries_subst_le (f := f)
    (fun R ↦ (decProg_queries (D := fun _ ↦ 0) hrep Γ o ω.1 _ R).1) _).trans
  apply Nat.mul_le_mul_right
  simpa using trial_queries_le P Q (fun R ↦ (f R).run o) (relationCount n m h) (List.ofFn ω.2)

/-- Every solver query in a trial is admissible and satisfies the decomposition size bound. -/
theorem trialNet_query_spec {D : ℕ → ℕ} (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ)
    (P Q : G) (n : ℕ) (o : BTN → Bool) (ω : Coins m h r (budget n m h))
    {X : BTN} (hX : X ∈ (trialNet hrep Γ P Q n ω).queries o) :
    X.Admissible D ∧ (X.numEdges : ℝ) ≤
      m * ℓ + (m + 1) * ℓ + 9 * (6 * ℓ + m * (Γ.net.numEdges + factorBaseEdges ℓ)) := by
  rw [trialNet, OracleProg.queries_subst] at hX
  obtain ⟨R, _, hR⟩ := List.mem_flatMap.1 hX
  refine ⟨decProg_queries_admissible hrep Γ hD hdegree hsize o ω.1 _ R hR, ?_⟩
  rw [((decProg_queries (D := D) hrep Γ o ω.1 (threshold n m h) R).2 X hR).2]
  exact decompEncoding_numEdges_le hrep Γ ω.1 _ R

theorem trialNet_sound [NeZero r] {D : ℕ → ℕ} (S : ContractionSolver D) (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ)
    {P Q : G} {ξ x : ZMod r} (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (n : ℕ) (ω : Coins m h r (budget n m h))
    (hx : (trialNet hrep Γ P Q n ω).run S.decide = some x) : x = ξ := by
  let O : DecompOracle rep m h (threshold n m h) := DecompOracle.ofSolver hrep Γ S hD hdegree hsize
  apply trial_sound hP hQ (dec := O.dec ω.1) (fun R A ha ↦ (O.sound ω.1 R A ha).2)
  rw [trialNet, OracleProg.run_subst] at hx
  exact hx

theorem bruteForce_sound [NeZero r] {P Q : G} {ξ x : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P) (hx : bruteForce P Q r = some x) :
    x = ξ := by
  classical
  simp only [bruteForce, Option.bind_eq_bind] at hx
  cases hj : (List.range r).find? (fun j : ℕ ↦ decide (j • P = Q)) with
  | none => simp [hj] at hx
  | some j =>
    have hcast : (j : ZMod r) = x := by simpa [hj] using hx
    have hlt := List.mem_range.1 (List.mem_of_find?_eq_some hj)
    have htest : decide (j • P = Q) = true :=
      List.find?_some (p := fun j : ℕ ↦ decide (j • P = Q)) hj
    have heq := of_decide_eq_true htest
    apply residue_nsmul_injective P hP
    change x.val • P = ξ.val • P
    rw [← hcast, ZMod.val_natCast_of_lt hlt, heq, hQ]

theorem bruteForce_complete [NeZero r] {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P) : bruteForce P Q r = some ξ := by
  classical
  cases hx : bruteForce P Q r with
  | none =>
    simp only [bruteForce, Option.bind_eq_bind] at hx
    cases hj : (List.range r).find? (fun j : ℕ ↦ decide (j • P = Q)) with
    | none =>
      have h := List.find?_eq_none.1 hj ξ.val (List.mem_range.2 (ZMod.val_lt ξ))
      simp [hQ] at h
    | some j => simp [hj] at hx
  | some x => rw [bruteForce_sound hP hQ hx]

theorem dlogProg_queries_le (P Q : G) (n t : ℕ) (coins : Fin t → Coins m h r (budget n m h))
    (o : BTN → Bool) :
    ((dlogProg hrep Γ P Q n t coins).queries o).length ≤ t * budget n m h * (m * ℓ + 1) := by
  unfold dlogProg
  split_ifs
  · simp
  · have hb := firstSome_queries_le o (List.ofFn fun j ↦ trialNet hrep Γ P Q n (coins j))
      (budget n m h * (m * ℓ + 1)) (by
        intro p hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
        exact trialNet_queries_le hrep Γ P Q n o (coins j))
    simpa [Nat.mul_assoc] using hb

/-- Every solver query of the whole algorithm is admissible and satisfies the decomposition size
bound. -/
theorem dlogProg_query_spec {D : ℕ → ℕ} (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ)
    (P Q : G) (n t : ℕ) (coins : Fin t → Coins m h r (budget n m h)) (o : BTN → Bool)
    {X : BTN} (hX : X ∈ (dlogProg hrep Γ P Q n t coins).queries o) :
    X.Admissible D ∧ (X.numEdges : ℝ) ≤
      m * ℓ + (m + 1) * ℓ + 9 * (6 * ℓ + m * (Γ.net.numEdges + factorBaseEdges ℓ)) := by
  unfold dlogProg at hX
  split_ifs at hX
  · simp at hX
  · obtain ⟨p, hp, hXp⟩ := mem_firstSome_queries o _ hX
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    exact trialNet_query_spec hrep Γ hD hdegree hsize P Q n o (coins j) hXp

theorem dlog_of_small_group [NeZero r] {D : ℕ → ℕ} (S : ContractionSolver D)
    {P Q : G} {ξ : ZMod r} (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    {n t : ℕ} (hsmall : (n : ℝ) < L₀ n m) (coins : Fin t → Coins m h r (budget n m h)) :
    dlog hrep Γ S P Q n t coins = some ξ := by
  simp [dlog, dlogProg, hsmall, bruteForce_complete hP hQ]

theorem dlog_sound [NeZero r] {D : ℕ → ℕ} (S : ContractionSolver D) (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ)
    {P Q : G} {ξ x : ZMod r} (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (n t : ℕ) (coins : Fin t → Coins m h r (budget n m h))
    (hx : dlog hrep Γ S P Q n t coins = some x) : x = ξ := by
  unfold dlog dlogProg at hx
  split_ifs at hx
  · exact bruteForce_sound hP hQ hx
  · apply firstSome_sound S.decide x ξ _ _ hx
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    exact trialNet_sound hrep Γ S hD hdegree hsize hP hQ n (coins j)

end ECDLog.Master

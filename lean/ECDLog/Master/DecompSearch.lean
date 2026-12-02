import ECDLog.BTN.Search
import ECDLog.Master.DecompNetwork

/-!
# Implementing a decomposition oracle by contraction search

The search of Lemma 11 (Decomposition search) of the paper: the contraction search of Lemma 1
(`ECDLog.BTN.searchProg`) on the decomposition network `ECDLog.Master.decompEncoding` finds a
decomposition of a target, or detects that there is none.

## Main definitions

* `ECDLog.Master.decProg`: the search for a decomposition of `R`, as a program over solver
  queries.
* `ECDLog.Master.DecompOracle.ofSolver`: the decomposition oracle that runs `decProg` with a
  contraction solver.

## Main results

* `ECDLog.Master.decProg_queries`: at most `m ℓ + 1` solver calls, each on a network with the
  edges of the decomposition network.
* `ECDLog.Master.decProg_queries_admissible`: every query is admissible if the solver's degree
  bound covers the decomposition network.
-/

namespace ECDLog.Master

universe u

variable {G : Type u} [AddCommMonoid G] {ℓ m h τ : ℕ} [Fact (ModulusFits ℓ h)]
  {rep : G → Fin ℓ → Bool} (hrep : Function.Injective rep)
  (Γ : Encoding _ (groupOpLang rep))

private abbrev summandIndex : Fin (m * ℓ) ≃ Fin m × Fin ℓ :=
  finProdFinEquiv.symm

private noncomputable def decompEndpoints (σ : Seed m h) (R : G) :
    (decompEncoding hrep Γ σ τ R).net.EndpointChoice
      (summandIndex.toEmbedding.trans (decompEncoding hrep Γ σ τ R).ι) :=
  (decompEncoding_isMultigraph hrep Γ σ τ R).endpointChoice _

private noncomputable def decode (rep : G → Fin ℓ → Bool)
    (w : Fin m × Fin ℓ → Bool) : Option (Fin m → G) :=
  open Classical in do
  if hw : ∃ A, tupleBits rep A = w then
    return hw.choose
  else
    none

omit [AddCommMonoid G] in
include hrep in
private theorem tupleBits_injective : Function.Injective (tupleBits (m := m) rep) := by
  intro A B hab
  exact funext fun i ↦ hrep (funext fun b ↦ congrFun hab (i, b))

omit [AddCommMonoid G] in
include hrep in
private theorem decode_tupleBits (A : Fin m → G) :
    decode rep (tupleBits rep A) = some A := by
  classical
  unfold decode
  rw [dite_eq_left ⟨A, rfl⟩]
  congr 1
  exact tupleBits_injective hrep
    (Classical.choose_spec (p := fun B ↦ tupleBits rep B = tupleBits rep A) ⟨A, rfl⟩)

-- Lift the search result to the universe of the decoded tuple for monadic sequencing.
private noncomputable def searchSummandBits (σ : Seed m h) (τ : ℕ) (R : G) :
    OracleProg BTN Bool (ULift.{u} (Option (Fin (m * ℓ) → Bool))) :=
  (BTN.searchProg (decompEndpoints (τ := τ) hrep Γ σ R)).bind fun result ↦ .done (ULift.up result)

/-- Search for the summand bits and decode the word if the search succeeds. -/
noncomputable def decProg (σ : Seed m h) (τ : ℕ) (R : G) :
    OracleProg BTN Bool (Option (Fin m → G)) := do
  let result ← searchSummandBits hrep Γ σ τ R
  match result.down with
  | none => return none
  | some word => return decode rep (word ∘ summandIndex.symm)

private theorem decompEncoding_admissible {D : ℕ → ℕ} (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ)
    (σ : Seed m h) (R : G) : (decompEncoding hrep Γ σ τ R).net.Admissible D := by
  let E := decompEncoding hrep Γ σ τ R
  have he : m * ℓ ≤ E.net.numEdges := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_prod] using E.net.natCard_le_numEdges E.ι
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at hsize
  have hΓ := decompEncoding_numEdges_ge hrep Γ σ τ R hm
  exact ⟨decompEncoding_isMultigraph hrep Γ σ τ R, hsize.trans he,
    (decompEncoding_degree_le hrep Γ σ τ R).trans (hdegree.trans (hD hΓ)),
    Encoding.card_normalize_le _⟩

/-- Decomposition search uses at most one query per summand bit, plus the initial test. -/
theorem decProg_queries {D : ℕ → ℕ} (o : BTN → Bool) (σ : Seed m h) (τ : ℕ) (R : G) :
    ((decProg hrep Γ σ τ R).queries o).length ≤ m * ℓ + 1 ∧
    ∀ X ∈ (decProg hrep Γ σ τ R).queries o,
      ((decompEncoding hrep Γ σ τ R).net.Admissible D → X.Admissible D) ∧
        X.numEdges = (decompEncoding hrep Γ σ τ R).net.numEdges := by
  have hqueries : (decProg hrep Γ σ τ R).queries o =
      (BTN.searchProg (decompEndpoints (τ := τ) hrep Γ σ R)).queries o := by
    simp only [decProg, searchSummandBits, OracleProg.bind_eq_bind, OracleProg.queries_bind,
      OracleProg.run_bind, OracleProg.queries_done, OracleProg.run_done, List.append_nil]
    cases (BTN.searchProg (decompEndpoints (τ := τ) hrep Γ σ R)).run o <;> simp
  rw [hqueries]
  exact BTN.searchProg_queries _ o

/-- Every query of the decomposition program is admissible under the solver's degree bound. -/
theorem decProg_queries_admissible {D : ℕ → ℕ} (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ)
    (o : BTN → Bool) (σ : Seed m h) (τ : ℕ) (R : G)
    {X : BTN} (hX : X ∈ (decProg hrep Γ σ τ R).queries o) : X.Admissible D :=
  ((decProg_queries hrep Γ o σ τ R).2 X hX).1
    (decompEncoding_admissible hrep Γ hD hdegree hsize σ R)

/-- An admissible contraction solver implements the abstract decomposition oracle. -/
noncomputable def DecompOracle.ofSolver {D : ℕ → ℕ} (S : ContractionSolver D) (hD : Monotone D)
    (hdegree : max Γ.net.degree (factorBaseDegree ℓ) ≤ D Γ.net.numEdges) (hsize : 2 ≤ m * ℓ) :
    DecompOracle rep m h τ := by
  have correctness (σ : Seed m h) (R : G) :=
    BTN.searchProg_spec (decompEndpoints (τ := τ) hrep Γ σ R) S
      ((decompEncoding hrep Γ σ τ R).encodes.reindex summandIndex)
      (decompEncoding_admissible (τ := τ) hrep Γ hD hdegree hsize σ R)
  refine ⟨fun σ R ↦ (decProg hrep Γ σ τ R).run S.decide, ?_, ?_⟩
  · intro σ R A hA
    simp only [decProg, searchSummandBits, OracleProg.bind_eq_bind, OracleProg.run_bind,
      OracleProg.run_done] at hA
    cases hw : (BTN.searchProg (decompEndpoints (τ := τ) hrep Γ σ R)).run S.decide with
    | none => simp [hw] at hA
    | some w =>
      obtain ⟨B, hB, hbits⟩ := (correctness σ R).1 w hw
      change tupleBits rep B = w ∘ summandIndex.symm at hbits
      simp only [hw] at hA
      change decode rep (w ∘ summandIndex.symm) = some A at hA
      rw [← hbits, decode_tupleBits hrep] at hA
      exact (Option.some.inj hA) ▸ hB
  · intro σ R hR hnone
    simp only [decProg, searchSummandBits, OracleProg.bind_eq_bind, OracleProg.run_bind,
      OracleProg.run_done] at hnone
    cases hw : (BTN.searchProg (decompEndpoints (τ := τ) hrep Γ σ R)).run S.decide with
    | none =>
      have hempty := (correctness σ R).2.mp hw
      obtain ⟨A, hA⟩ := hR
      have hmem : (tupleBits rep A ∘ summandIndex) ∈
          {w | w ∘ summandIndex.symm ∈ decompLang rep σ τ R} := by
        exact ⟨A, hA, funext fun i ↦ by simp⟩
      rw [hempty] at hmem
      exact hmem.elim
    | some w =>
      obtain ⟨A, _, hbits⟩ := (correctness σ R).1 w hw
      change tupleBits rep A = w ∘ summandIndex.symm at hbits
      simp only [hw] at hnone
      change decode rep (w ∘ summandIndex.symm) = none at hnone
      rw [← hbits, decode_tupleBits hrep] at hnone
      cases hnone

end ECDLog.Master

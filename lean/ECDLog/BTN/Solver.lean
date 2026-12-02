import ECDLog.BTN.Multigraph

/-!
# Contraction solvers

The correctness guarantee applies to multigraphs with at least two edges and with the bounds
in `BTN.Admissible`. The linear vertex bound is a sufficient special case of the paper's
polynomial vertex bound. Running time, description length, and predicate time are left informal.
-/

namespace ECDLog

/-- The structural conditions under which a solver with degree bound `D` must be correct. -/
structure BTN.Admissible (D : ℕ → ℕ) (N : BTN) : Prop where
  isMultigraph : N.IsMultigraph
  two_le : 2 ≤ N.numEdges
  degree_le : N.degree ≤ D N.numEdges
  card_V_le : Fintype.card N.V ≤ 2 * N.numEdges + 1

/-- A decision contraction solver (paper's Definition 2). -/
structure ContractionSolver (D : ℕ → ℕ) where
  /-- The solver's Boolean answer. -/
  decide : BTN → Bool
  /-- On admissible inputs, the answer detects positive contraction. -/
  decide_iff : ∀ N : BTN, N.Admissible D → (decide N = true ↔ 0 < N.contract)

/-- The ideal solver that tests the exact contraction. -/
noncomputable def ContractionSolver.exact (D : ℕ → ℕ) : ContractionSolver D := by
  classical
  exact ⟨fun N ↦ Decidable.decide (0 < N.contract), fun _ _ ↦ by simp⟩

end ECDLog

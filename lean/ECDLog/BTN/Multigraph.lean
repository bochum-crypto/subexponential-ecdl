import ECDLog.BTN.Encoding
import Mathlib.Tactic.IntervalCases

/-!
# Completing a BTN to a multigraph

The paper defines BTNs on multigraphs: every edge has exactly two (distinct) endpoints. Our
`ECDLog.BTN` allows free edges with fewer endpoints. This file adds, for every edge with
`k < 2` endpoints, `2 - k` terminal vertices with the constant-true predicate, as the paper
does for interface edges. The completion has the same edges and satisfying assignments, and
its degree is at most `max (degree N) 1`.

## Main definitions

* `ECDLog.BTN.IsMultigraph`: every edge is incident to exactly two vertices.
* `ECDLog.BTN.toMultigraph`: the completion.
* `ECDLog.HasMultigraphEncoding`: an encoding on a multigraph, with size bounds.

## Main results

* `ECDLog.BTN.isMultigraph_toMultigraph`, `ECDLog.BTN.sat_toMultigraph`,
  `ECDLog.BTN.degree_toMultigraph_le`.
* `ECDLog.HasEncoding.hasMultigraphEncoding`: every encoding can be completed to one on a
  multigraph, with the same edges and degree at most `max δ 1`.
* `ECDLog.HasParsimoniousEncoding.hasParsimoniousMultigraphEncoding`: the same for parsimonious
  encodings.
-/

namespace ECDLog

namespace BTN

variable (N : BTN)

/-- The vertices incident to an edge. -/
def endpoints (e : N.E) : Finset N.V :=
  Finset.univ.filter fun v ↦ e ∈ N.inc v

/-- The number of vertices incident to an edge (`0`, `1` or `2`). -/
def endpointCount (e : N.E) : ℕ :=
  (N.endpoints e).card

@[simp]
theorem mem_endpoints {e : N.E} {v : N.V} : v ∈ N.endpoints e ↔ e ∈ N.inc v := by
  simp [endpoints]

theorem endpointCount_le_two (e : N.E) : N.endpointCount e ≤ 2 :=
  N.card_le_two e _ fun _ hv ↦ (N.mem_endpoints).1 hv

/-- A BTN is a *multigraph* BTN (Definition 1 of the paper) if every edge has
exactly two endpoints. Since incidence is a set, there are no self-loops. -/
def IsMultigraph : Prop :=
  ∀ e, N.endpointCount e = 2

/-- The edges incident to the terminal vertex `(e, i)`: the edge `e` if `i < 2 - k`, where `k`
is the number of endpoints of `e`, and nothing otherwise. -/
def terminalInc (e : N.E) (i : Fin 2) : Finset N.E :=
  if i.val < 2 - N.endpointCount e then {e} else ∅

theorem mem_terminalInc {e e' : N.E} {i : Fin 2} :
    e ∈ N.terminalInc e' i ↔ e' = e ∧ i.val < 2 - N.endpointCount e := by
  unfold terminalInc
  split_ifs with h
  · simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, -⟩
      rfl
  · simp only [Finset.notMem_empty, false_iff, not_and]
    rintro rfl
    exact h

/-- The terminal indices attached to an edge with `k` endpoints. -/
theorem card_filter_fin_two {k : ℕ} (hk : k ≤ 2) :
    (Finset.univ.filter fun i : Fin 2 ↦ i.val < 2 - k).card = 2 - k := by
  interval_cases k <;> decide

variable [DecidableEq N.V]

/-- Complete a BTN to a multigraph BTN by attaching terminal vertices with the constant-true
predicate (see `ECDLog.BTN.terminalInc`). -/
@[reducible]
def toMultigraph : BTN where
  V := N.V ⊕ N.E × Fin 2
  E := N.E
  inc w := Sum.elim N.inc (fun p ↦ N.terminalInc p.1 p.2) w
  pred w := Sum.elim N.pred (fun _ _ ↦ True) w
  pred_congr
    | .inl v => N.pred_congr v
    | .inr _ => fun _ _ _ _ ↦ trivial
  card_le_two e s hs := by
    -- The incident vertices of `e` are its `k` old endpoints and `2 - k` terminals.
    have hs' : s ⊆ (N.endpoints e).map .inl ∪
        ((Finset.univ.filter fun i : Fin 2 ↦ i.val < 2 - N.endpointCount e).map
          ⟨fun i ↦ .inr (e, i), fun _ _ h ↦ by simpa using h⟩) := by
      intro w hw
      have := hs w hw
      rcases w with v | ⟨e', i⟩
      · simpa using this
      · obtain ⟨rfl, hi⟩ := N.mem_terminalInc.1 this
        refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨i, ?_, rfl⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    refine (Finset.card_le_card hs').trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_map, card_filter_fin_two (N.endpointCount_le_two e)]
    have := N.endpointCount_le_two e
    rw [endpointCount] at this ⊢
    omega

@[simp]
theorem sat_toMultigraph {x : N.E → Bool} : N.toMultigraph.Sat x ↔ N.Sat x :=
  ⟨fun h v ↦ h (.inl v), fun h w ↦ match w with
    | .inl v => h v
    | .inr _ => trivial⟩

theorem degree_toMultigraph_le : N.toMultigraph.degree ≤ max N.degree 1 := by
  rw [degree_le_iff]
  rintro (v | ⟨e, i⟩)
  · exact (N.card_inc_le_degree v).trans (le_max_left _ _)
  · simp only [toMultigraph, Sum.elim_inr, terminalInc]
    split_ifs <;> simp

theorem isMultigraph_toMultigraph : N.toMultigraph.IsMultigraph := by
  intro e
  -- Count old endpoints and attached terminals separately.
  have hsplit : N.toMultigraph.endpoints e =
      (N.endpoints e).map .inl ∪
        (Finset.univ.filter fun i : Fin 2 ↦ i.val < 2 - N.endpointCount e).map
          ⟨fun i ↦ .inr (e, i), fun _ _ h ↦ by simpa using h⟩ := by
    ext (v | ⟨e', i⟩)
    · rw [N.toMultigraph.mem_endpoints]
      simp [toMultigraph]
    · rw [mem_endpoints, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      simp only [toMultigraph, Sum.elim_inr, mem_terminalInc, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, hi⟩
        exact Or.inr ⟨i, hi, rfl⟩
      · rintro (⟨_, -, h⟩ | ⟨j, hj, h⟩)
        · cases h
        · cases h
          exact ⟨rfl, hj⟩
  have hk := N.endpointCount_le_two e
  rw [endpointCount, hsplit, Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
    Finset.card_map, Finset.card_map, card_filter_fin_two hk]
  rw [endpointCount] at hk ⊢
  omega

/-- The multigraph completion encodes the same language. -/
theorem Encodes.toMultigraph {I : Type*} {ι : I ↪ N.E} {L : Set (I → Bool)}
    (h : N.Encodes ι L) : N.toMultigraph.Encodes ι L :=
  ⟨fun w ↦ by simp only [h.mem_iff, sat_toMultigraph]⟩

/-- The multigraph completion keeps parsimony. -/
theorem EncodesParsimoniously.toMultigraph {I : Type*} {ι : I ↪ N.E} {L : Set (I → Bool)}
    (h : N.EncodesParsimoniously ι L) : N.toMultigraph.EncodesParsimoniously ι L where
  toEncodes := Encodes.toMultigraph N h.toEncodes
  injOn _ hx _ hy hxy := h.injOn (N.sat_toMultigraph.1 hx) (N.sat_toMultigraph.1 hy) hxy

end BTN

/-- `L` has an encoding on a multigraph (Definitions 1 and 3 of the paper)
with at most `s` edges and degree at most `δ`. -/
def HasMultigraphEncoding {I : Type} (L : Set (I → Bool)) (s δ : ℝ) : Prop :=
  ∃ G : Encoding I L, G.net.IsMultigraph ∧ (G.net.numEdges : ℝ) ≤ s ∧ (G.net.degree : ℝ) ≤ δ

/-- Completing the network of an encoding to a multigraph keeps the edges, and the degree
bound if it is at least `1`. -/
theorem HasEncoding.hasMultigraphEncoding {I : Type} {L : Set (I → Bool)} {s δ : ℝ}
    (h : HasEncoding L s δ) (hδ : 1 ≤ δ) : HasMultigraphEncoding L s δ := by
  classical
  obtain ⟨G, hs, hd⟩ := h
  refine ⟨{ net := G.net.toMultigraph, ι := G.ι
            encodes := G.encodes.toMultigraph },
    G.net.isMultigraph_toMultigraph, hs, ?_⟩
  have h1 : ((G.net.toMultigraph.degree : ℕ) : ℝ) ≤ ((max G.net.degree 1 : ℕ) : ℝ) := by
    exact_mod_cast G.net.degree_toMultigraph_le
  push_cast at h1
  exact h1.trans (max_le hd hδ)

/-- `L` has a parsimonious encoding on a multigraph with at most `s` edges and degree at most
`δ`. -/
def HasParsimoniousMultigraphEncoding {I : Type} (L : Set (I → Bool)) (s δ : ℝ) : Prop :=
  ∃ G : ParsimoniousEncoding I L, G.net.IsMultigraph ∧ (G.net.numEdges : ℝ) ≤ s ∧
    (G.net.degree : ℝ) ≤ δ

/-- A parsimonious encoding on a multigraph is in particular an encoding on a multigraph. -/
theorem HasParsimoniousMultigraphEncoding.hasMultigraphEncoding {I : Type} {L : Set (I → Bool)}
    {s δ : ℝ} (h : HasParsimoniousMultigraphEncoding L s δ) : HasMultigraphEncoding L s δ :=
  let ⟨G, hG⟩ := h
  ⟨G.toEncoding, hG⟩

/-- Completing the network of a parsimonious encoding to a multigraph keeps parsimony and the
edges, and the degree bound if it is at least `1`. So Lemmas 2 and 8,
Theorem 3, Corollary 1 and point addition hold on multigraphs. -/
theorem HasParsimoniousEncoding.hasParsimoniousMultigraphEncoding {I : Type}
    {L : Set (I → Bool)} {s δ : ℝ} (h : HasParsimoniousEncoding L s δ) (hδ : 1 ≤ δ) :
    HasParsimoniousMultigraphEncoding L s δ := by
  classical
  obtain ⟨G, hs, hd⟩ := h
  refine ⟨{ net := G.net.toMultigraph, ι := G.ι
            encodes := BTN.Encodes.toMultigraph _ G.encodes
            parsimonious := BTN.EncodesParsimoniously.toMultigraph _ G.parsimonious },
    G.net.isMultigraph_toMultigraph, hs, ?_⟩
  have h1 : ((G.net.toMultigraph.degree : ℕ) : ℝ) ≤ ((max G.net.degree 1 : ℕ) : ℝ) := by
    exact_mod_cast G.net.degree_toMultigraph_le
  push_cast at h1
  exact h1.trans (max_le hd hδ)


end ECDLog

import ECDLog.BTN.Compose
import ECDLog.BTN.Multigraph

/-!
# Bounding the number of vertices

Theorem 1 (Theorem D.1 of the OpenAI document) of the paper requires `poly(s)` vertices for a
network with `s` edges. A vertex without edges has a constant predicate, so all such vertices can be
merged into one. The other vertices have an edge each, and an edge has at most two endpoints. So
every BTN has an equivalent one with the same edges and at most `2 |E| + 1` vertices, whatever the
gadgets it was built from.

## Main definitions

* `ECDLog.BTN.normalize`: merge the vertices without edges into one.
* `ECDLog.Encoding.normalize`: the same for an encoding.

## Main results

* `ECDLog.BTN.sat_normalize`: the normalized network has the same satisfying assignments.
* `ECDLog.BTN.degree_normalize_le`, `ECDLog.BTN.isMultigraph_normalize`: it keeps the degree bound
  and the multigraph property.
* `ECDLog.BTN.card_normalize_le`: it has at most `2 |E| + 1` vertices.
-/

open Finset

namespace ECDLog

namespace BTN

variable (N : BTN)

/-- Merge the vertices of `N` without edges into one vertex, `none`, which checks all their
predicates. The vertices with edges stay as they are. -/
@[reducible]
def normalize : BTN where
  V := Option {v : N.V // (N.inc v).Nonempty}
  E := N.E
  inc w := w.elim ∅ fun v ↦ N.inc v.1
  pred w x := w.elim (∀ v, N.inc v = ∅ → N.pred v x) fun v ↦ N.pred v.1 x
  pred_congr := by
    rintro (_ | v) x y hxy hx
    · exact fun v hv ↦ N.pred_congr v x y (by simp [hv]) (hx v hv)
    · exact N.pred_congr v.1 x y hxy hx
  card_le_two e s hs := by
    have hsub : s ⊆ s.eraseNone.map Function.Embedding.some := by
      rintro (_ | v) hv
      · simpa using hs _ hv
      · simpa using hv
    refine (card_le_card hsub).trans ?_
    rw [card_map, ← card_map (Function.Embedding.subtype _)]
    refine N.card_le_two e _ fun v hv ↦ ?_
    obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
    exact hs _ (mem_eraseNone.1 hv')

@[simp]
theorem sat_normalize {x : N.E → Bool} : N.normalize.Sat x ↔ N.Sat x := by
  constructor
  · intro h v
    by_cases hv : (N.inc v).Nonempty
    · exact h (some ⟨v, hv⟩)
    · exact h none v (not_nonempty_iff_eq_empty.1 hv)
  · rintro h (_ | v)
    · exact fun v _ ↦ h v
    · exact h v.1

theorem numEdges_normalize : N.normalize.numEdges = N.numEdges :=
  rfl

theorem degree_normalize_le : N.normalize.degree ≤ N.degree := by
  rw [degree_le_iff]
  rintro (_ | v)
  · simp [normalize]
  · exact N.card_inc_le_degree v.1

/-- Merging keeps the number of endpoints of each edge, so multigraphs stay multigraphs. -/
theorem isMultigraph_normalize (h : N.IsMultigraph) :
    N.normalize.IsMultigraph := by
  intro e
  rw [← h e]
  refine (card_bij (fun v hv ↦ some ⟨v, e, N.mem_endpoints.1 hv⟩) ?_ ?_ ?_).symm
  · intro v hv
    exact N.normalize.mem_endpoints.2 (N.mem_endpoints.1 hv)
  · intro v _ w _ hvw
    exact congrArg Subtype.val (Option.some.inj hvw)
  · rintro (_ | v) hv
    · simpa [normalize] using N.normalize.mem_endpoints.1 hv
    · exact ⟨v.1, N.mem_endpoints.2 (N.normalize.mem_endpoints.1 hv), rfl⟩

/-- **The vertex bound**: the normalized network has at most `2 |E| + 1` vertices. -/
theorem card_normalize_le :
    Fintype.card (Option {v : N.V // (N.inc v).Nonempty}) ≤ 2 * Fintype.card N.E + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype]
  refine Nat.succ_le_succ (le_trans ?_ N.sum_card_inc_le)
  rw [card_eq_sum_ones]
  refine (sum_le_sum fun v hv ↦ ?_).trans (sum_le_sum_of_subset (subset_univ _))
  exact card_pos.2 (mem_filter.1 hv).2

end BTN

/-- The network of an encoding with its vertices without edges merged into one. -/
def Encoding.normalize {I : Type} {L : Set (I → Bool)} (G : Encoding I L) : Encoding I L where
  net := G.net.normalize
  ι := G.ι
  encodes := ⟨fun w ↦ by simp only [G.encodes.mem_iff, BTN.sat_normalize]⟩

/-- The normalized encoding has at most `2 |E| + 1` vertices. -/
theorem Encoding.card_normalize_le {I : Type} {L : Set (I → Bool)} (G : Encoding I L) :
    Fintype.card G.normalize.V ≤ 2 * G.normalize.net.numEdges + 1 := by
  rw [BTN.numEdges, Nat.card_eq_fintype_card]
  exact G.net.card_normalize_le

end ECDLog

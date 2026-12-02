import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Boolean tensor networks

This file defines Boolean tensor networks (BTNs), their contraction, and what it means for a
BTN to (parsimoniously) encode a language (Definitions 1 and 3 of the
paper).

## Design

The paper defines a BTN on an undirected multigraph without self-loops. We use a slightly
more flexible model that is better suited to composing networks: every vertex `v` has a finite
set `N.inc v` of incident edges, and every edge is incident to *at most* two vertices. An edge
with fewer than two endpoints is a *free* edge; the paper models such an edge by a degree-one
terminal vertex with the constant-true predicate. `ECDLog.BTN.toMultigraph` in
`ECDLog.BTN.Multigraph` performs exactly this completion and shows that it changes neither the
edges nor the satisfying assignments, and the degree only up to `max · 1`.

A vertex predicate is a predicate on *all* edge assignments that depends only on the edges
incident to the vertex (`BTN.pred_congr`). This is equivalent to the paper's predicate
`P_v : {0,1}^{deg v} → {0,1}` (with incident edges in some fixed order), and avoids dependent
types when networks are built and combined.

## Main definitions

* `ECDLog.BTN`: a Boolean tensor network with vertex type `V` and edge type `E`.
* `ECDLog.BTN.Sat`: an assignment satisfies every vertex predicate.
* `ECDLog.BTN.contract`: the Boolean tensor contraction, the number of satisfying assignments.
* `ECDLog.BTN.numEdges`, `ECDLog.BTN.degree`: size and maximal vertex degree.
* `ECDLog.BTN.Encodes`, `ECDLog.BTN.EncodesParsimoniously`: encodings of a language through
  interface edges.

## Main results

* `ECDLog.BTN.EncodesParsimoniously.contract_eq_ncard`: the contraction of a parsimonious
  encoding of `L` is `|L|`.
-/

namespace ECDLog

universe u w

/-- A *Boolean tensor network* with vertices `V` and edges `E`.

Each vertex `v` has a finite set `inc v` of incident edges and a predicate `pred v` on edge
assignments `x : E → Bool` that only depends on the values of `x` on `inc v`. Each edge is
incident to at most two vertices. -/
structure BTN where
  /-- The vertices. -/
  V : Type u
  /-- The edges. -/
  E : Type w
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  [instDecidableEqE : DecidableEq E]
  /-- The edges incident to a vertex. -/
  inc : V → Finset E
  /-- The predicate of a vertex, as a predicate on full edge assignments. -/
  pred : V → (E → Bool) → Prop
  /-- The predicate of `v` only depends on the edges incident to `v`. -/
  pred_congr : ∀ v x y, (∀ e ∈ inc v, x e = y e) → pred v x → pred v y
  /-- Every edge is incident to at most two vertices. -/
  card_le_two : ∀ (e : E) (s : Finset V), (∀ v ∈ s, e ∈ inc v) → s.card ≤ 2

attribute [instance] BTN.instFintypeV BTN.instFintypeE BTN.instDecidableEqE

namespace BTN

variable {I : Type*} (N : BTN)

/-- An assignment of bits to the edges is *satisfying* if every vertex predicate holds. -/
def Sat (x : N.E → Bool) : Prop :=
  ∀ v, N.pred v x

/-- The *Boolean tensor contraction*: the number of satisfying assignments. -/
noncomputable def contract : ℕ :=
  Nat.card {x : N.E → Bool // N.Sat x}

/-- The number of edges of the network. -/
noncomputable def numEdges (N : BTN) : ℕ :=
  Nat.card N.E

/-- The *degree* of the network: the maximal number of edges incident to a vertex. -/
def degree : ℕ :=
  Finset.univ.sup fun v ↦ (N.inc v).card

theorem card_inc_le_degree (v : N.V) : (N.inc v).card ≤ N.degree :=
  Finset.le_sup (f := fun v ↦ (N.inc v).card) (Finset.mem_univ v)

theorem degree_le_iff {k : ℕ} : N.degree ≤ k ↔ ∀ v, (N.inc v).card ≤ k := by
  simp [degree]

/-- A network has at least as many edges as interface positions. -/
theorem natCard_le_numEdges (ι : I ↪ N.E) : Nat.card I ≤ N.numEdges :=
  Nat.card_le_card_of_injective ι ι.injective

/-- `N` *encodes* the language `L ⊆ {0,1}^I` through the interface edges `ι` if a word lies
in `L` exactly when it extends to a satisfying assignment. -/
structure Encodes (ι : I ↪ N.E) (L : Set (I → Bool)) : Prop where
  /-- Words of `L` are exactly the interface values of satisfying assignments. -/
  mem_iff : ∀ w, w ∈ L ↔ ∃ x, N.Sat x ∧ x ∘ ι = w

/-- `N` encodes `L` *parsimoniously* through `ι` if, moreover, every word of `L` has exactly
one satisfying extension, i.e. satisfying assignments are determined by their interface
values. -/
structure EncodesParsimoniously (ι : I ↪ N.E) (L : Set (I → Bool)) : Prop
    extends N.Encodes ι L where
  /-- Satisfying assignments are determined by their values on the interface. -/
  injOn : Set.InjOn (fun x : N.E → Bool ↦ x ∘ ι) {x | N.Sat x}

variable {N}

namespace Encodes

variable {ι : I ↪ N.E} {L : Set (I → Bool)}

theorem comp_mem (h : N.Encodes ι L) {x : N.E → Bool} (hx : N.Sat x) : x ∘ ι ∈ L :=
  (h.mem_iff _).2 ⟨x, hx, rfl⟩

theorem exists_sat (h : N.Encodes ι L) {w : I → Bool} (hw : w ∈ L) :
    ∃ x, N.Sat x ∧ x ∘ ι = w :=
  (h.mem_iff w).1 hw

/-- The language encoded by `N` through `ι` is the image of the satisfying assignments. -/
theorem eq_image (h : N.Encodes ι L) : L = (fun x ↦ x ∘ ι) '' {x | N.Sat x} := by
  ext w
  simp [h.mem_iff]

/-- The encoded language is uniquely determined by the network and the interface. -/
theorem unique {L' : Set (I → Bool)} (h : N.Encodes ι L) (h' : N.Encodes ι L') : L = L' :=
  h.eq_image.trans h'.eq_image.symm

/-- A network encodes some language through any interface. -/
theorem image (N : BTN) (ι : I ↪ N.E) :
    N.Encodes ι ((fun x ↦ x ∘ ι) '' {x | N.Sat x}) :=
  ⟨fun w ↦ by simp⟩

theorem contract_pos_iff (h : N.Encodes ι L) : 0 < N.contract ↔ L.Nonempty := by
  rw [contract, Nat.card_pos_iff, h.eq_image, Set.image_nonempty]
  simp only [and_iff_left (inferInstance : Finite _)]
  exact ⟨fun ⟨x⟩ ↦ ⟨x.1, x.2⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩⟩⟩

end Encodes

namespace EncodesParsimoniously

variable {ι : I ↪ N.E} {L : Set (I → Bool)}

theorem existsUnique (h : N.EncodesParsimoniously ι L) {w : I → Bool} (hw : w ∈ L) :
    ∃! x, N.Sat x ∧ x ∘ ι = w := by
  obtain ⟨x, hx, rfl⟩ := h.exists_sat hw
  exact ⟨x, ⟨hx, rfl⟩, fun y ⟨hy, hyx⟩ ↦ h.injOn hy hx hyx⟩

/-- The contraction of a parsimonious encoding of `L` is the size of `L`. -/
theorem contract_eq_ncard (h : N.EncodesParsimoniously ι L) : N.contract = L.ncard := by
  rw [contract, h.eq_image, h.injOn.ncard_image, ← Nat.card_coe_set_eq]
  rfl

end EncodesParsimoniously

end BTN

end ECDLog

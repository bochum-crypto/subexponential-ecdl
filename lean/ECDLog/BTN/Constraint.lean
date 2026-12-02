import ECDLog.BTN.Encoding

/-!
# Constraint networks

A *constraint network* is a BTN without the bound on the number of endpoints of an edge: a
family of local constraints on a common set of bits. Gadgets are most easily composed as
constraint networks. `ECDLog.CNet.toBTN` turns a constraint network into a BTN by giving each
use of an edge its own copy and tying the copies of an edge together by a chain of equality
vertices of degree `3`. This multiplies the size by a constant and keeps the degree
(up to `max · 3`), the satisfying assignments and parsimony.

## Main definitions

* `ECDLog.CNet V E`: constraint networks.
* `ECDLog.CNet.toBTN`: the equivalent BTN.

## Main results

* `ECDLog.CNet.sat_toBTN_iff`: satisfying assignments of the BTN are the extensions of those
  of the constraint network.
* `ECDLog.CNet.numEdges_toBTN`, `ECDLog.CNet.degree_toBTN`: `|E| + 2 ∑_v |inc v|` edges and
  degree at most `max (max_v |inc v|) 3`.
-/

namespace ECDLog

open Finset

/-- A *constraint network*: each vertex constrains the bits of finitely many edges. -/
structure CNet (V E : Type*) where
  /-- The edges a vertex constrains. -/
  inc : V → Finset E
  /-- The constraint of a vertex. -/
  pred : V → (E → Bool) → Prop
  /-- The constraint of `v` only depends on the edges in `inc v`. -/
  pred_congr : ∀ v x y, (∀ e ∈ inc v, x e = y e) → pred v x → pred v y

namespace CNet

universe u w

variable {V : Type u} {E : Type w} (M : CNet V E)

/-- An assignment satisfies every constraint. -/
def Sat (x : E → Bool) : Prop :=
  ∀ v, M.pred v x

/-- The total number of incidences `∑_v |inc v|`. -/
def totalInc [Fintype V] : ℕ :=
  ∑ v, (M.inc v).card

/-- The largest number of edges constrained by one vertex. -/
def maxInc [Fintype V] : ℕ :=
  univ.sup fun v ↦ (M.inc v).card

theorem card_inc_le_maxInc [Fintype V] (v : V) : (M.inc v).card ≤ M.maxInc :=
  le_sup (f := fun v ↦ (M.inc v).card) (mem_univ v)

theorem maxInc_le_iff [Fintype V] {k : ℕ} : M.maxInc ≤ k ↔ ∀ v, (M.inc v).card ≤ k := by
  simp [maxInc]

/-- `M` encodes `L` through `ι`. -/
def Encodes {I : Type*} (ι : I ↪ E) (L : Set (I → Bool)) : Prop :=
  ∀ w, w ∈ L ↔ ∃ x, M.Sat x ∧ x ∘ ι = w

/-- Satisfying assignments are determined by their interface values. -/
def InjOnSat {I : Type*} (ι : I ↪ E) : Prop :=
  Set.InjOn (fun x : E → Bool ↦ x ∘ ι) {x | M.Sat x}

/-! ### The equality chains -/

section Chain

variable [Fintype V] [DecidableEq E]

/-- The vertices constraining an edge. -/
def users (e : E) : Finset V :=
  univ.filter fun v ↦ e ∈ M.inc v

/-- The uses of edges: pairs `(e, n)` with `n` below the number of users of `e`. -/
def Use : Type w :=
  {p : E × ℕ // p.2 < (M.users p.1).card}

instance : DecidableEq M.Use :=
  inferInstanceAs (DecidableEq {p : E × ℕ // p.2 < (M.users p.1).card})

theorem Use.ext {p q : M.Use} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

instance [Finite E] : Finite M.Use := by
  refine Finite.of_injective (β := E × Fin (Fintype.card V + 1))
    (fun p ↦ (p.1.1, ⟨p.1.2, ?_⟩)) ?_
  · have := card_le_univ (M.users p.1.1)
    have := p.2
    omega
  · intro p q h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Use.ext M h.1 h.2

noncomputable instance [Finite E] : Fintype M.Use :=
  Fintype.ofFinite _

/-- The position of `v` among the users of `e`. -/
noncomputable def pos (v : V) (e : E) (h : e ∈ M.inc v) : M.Use :=
  ⟨(e, ((M.users e).equivFin ⟨v, by simp [users, h]⟩).val), Fin.isLt _⟩

/-- The edges of the BTN: the original edges, one copy per use, one chain link per use. -/
abbrev Edge : Type w :=
  E ⊕ M.Use ⊕ M.Use

/-- The vertices of the BTN: the original vertices and one hub per use. -/
abbrev Vert : Type (max u w) :=
  V ⊕ M.Use

/-- The copy of a use. -/
def copy (p : M.Use) : M.Edge := .inr (.inl p)

/-- The chain link after a use. -/
def link (p : M.Use) : M.Edge := .inr (.inr p)

/-- The edge before a use in the chain of its edge: the original edge for the first use, the
link after the previous use otherwise. -/
def prev (p : M.Use) : M.Edge :=
  if p.1.2 = 0 then .inl p.1.1 else
    link M ⟨(p.1.1, p.1.2 - 1), by have := p.2; simp only; omega⟩

theorem prev_ne_copy (p q : M.Use) : M.prev p ≠ M.copy q := by
  unfold prev copy link
  split_ifs <;> simp

theorem link_ne_copy (p q : M.Use) : M.link p ≠ M.copy q := by
  simp [copy, link]

theorem prev_eq_inl {p : M.Use} {e : E} (h : M.prev p = .inl e) : p.1 = (e, 0) := by
  unfold prev link at h
  split_ifs at h with h0
  exact Prod.ext (Sum.inl.inj h) h0

theorem prev_eq_link {p q : M.Use} (h : M.prev p = M.link q) :
    p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 + 1 := by
  unfold prev link at h
  split_ifs at h with h0
  have h' := Sum.inr.inj (Sum.inr.inj h)
  have h1 := congrArg (fun r : M.Use ↦ r.1.1) h'
  have h2 := congrArg (fun r : M.Use ↦ r.1.2) h'
  simp only at h1 h2
  exact ⟨h1, by omega⟩

variable [DecidableEq V]

/-- The values a vertex of `M` reads in the BTN: the copies of its edges. -/
noncomputable def readVals (v : V) (y : M.Edge → Bool) : E → Bool :=
  fun e ↦ if h : e ∈ M.inc v then y (copy M (M.pos v e h)) else y (.inl e)

/-- The edges incident to a vertex of the BTN. -/
noncomputable def incB : M.Vert → Finset M.Edge :=
  Sum.elim (fun v ↦ (M.inc v).attach.image fun e ↦ copy M (M.pos v e.1 e.2))
    fun p ↦ {copy M p, link M p, prev M p}

/-- The predicates of the BTN. -/
noncomputable def predB : M.Vert → (M.Edge → Bool) → Prop :=
  Sum.elim (fun v y ↦ M.pred v (readVals M v y))
    fun p y ↦ y (copy M p) = y (prev M p) ∧ y (link M p) = y (prev M p)

omit [DecidableEq V] in
theorem copy_mem_incB (v : V) (e : E) (h : e ∈ M.inc v) :
    copy M (M.pos v e h) ∈ M.incB (.inl v) :=
  mem_image.2 ⟨⟨e, h⟩, mem_attach _ _, rfl⟩

/-- The BTN of a constraint network. -/
@[reducible]
noncomputable def toBTN [Fintype E] : BTN where
  V := M.Vert
  E := M.Edge
  inc := M.incB
  pred := M.predB
  pred_congr := by
    rintro (v | p) y y' hyy' hy
    · refine M.pred_congr v _ _ (fun e he ↦ ?_) hy
      simp only [readVals, he, dite_true]
      exact hyy' _ (M.copy_mem_incB v e he)
    · obtain ⟨h₁, h₂⟩ := hy
      have hc := hyy' (copy M p) (by simp [incB])
      have hl := hyy' (link M p) (by simp [incB])
      have hp := hyy' (prev M p) (by simp [incB])
      exact ⟨by rw [← hc, ← hp]; exact h₁, by rw [← hl, ← hp]; exact h₂⟩
  card_le_two e' s hs := by
    rcases e' with e | p | p
    · -- An original edge: only the hub of its first use.
      have hmem : ∀ w ∈ s, ∃ q : M.Use, w = .inr q ∧ q.1 = (e, 0) := by
        intro w hw
        have := hs w hw
        rcases w with v | q
        · simp [incB, copy] at this
        · simp only [incB, Sum.elim_inr, mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · simp [copy] at h
          · simp [link] at h
          · exact ⟨q, rfl, prev_eq_inl M h.symm⟩
      refine (card_le_one.2 fun w hw w' hw' ↦ ?_).trans (by norm_num)
      obtain ⟨q, rfl, hq⟩ := hmem w hw
      obtain ⟨q', rfl, hq'⟩ := hmem w' hw'
      rw [Subtype.ext (hq.trans hq'.symm)]
    · -- A copy: the user it belongs to and its hub.
      set v₀ : V := ((M.users p.1.1).equivFin.symm ⟨p.1.2, p.2⟩).1
      have : s ⊆ {.inl v₀, .inr p} := by
        intro w hw
        have := hs w hw
        rcases w with v | q
        · simp only [incB, Sum.elim_inl, mem_image, mem_attach, true_and, copy,
            Sum.inr.injEq, Sum.inl.injEq] at this
          obtain ⟨⟨e', he'⟩, h⟩ := this
          have hee : e' = p.1.1 := congrArg (fun p : M.Use ↦ p.1.1) h
          subst hee
          have hpos : ((M.users p.1.1).equivFin ⟨v, by simp [users, he']⟩) =
              ⟨p.1.2, p.2⟩ :=
            Fin.ext (congrArg (fun p : M.Use ↦ p.1.2) h)
          have : v = v₀ := by
            simp only [v₀, ← hpos, Equiv.symm_apply_apply]
          simp [this]
        · simp only [incB, Sum.elim_inr, mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · simp only [copy, Sum.inr.injEq, Sum.inl.injEq] at h
            simp [h]
          · exact absurd h.symm (link_ne_copy M _ _)
          · exact absurd h.symm (prev_ne_copy M _ _)
      exact (card_le_card this).trans (card_insert_le _ _)
    · -- A link: the hub of its use and the hub of the next use.
      have hmem : ∀ w ∈ s, w ≠ .inr p → ∃ q : M.Use, w = .inr q ∧
          q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 + 1 := by
        intro w hw hwp
        have := hs w hw
        rcases w with v | q
        · simp [incB, copy, link] at this
        · simp only [incB, Sum.elim_inr, mem_insert, mem_singleton] at this
          rcases this with h | h | h
          · simp [copy] at h
          · simp only [link, Sum.inr.injEq] at h
            exact absurd (congrArg Sum.inr h.symm) hwp
          · exact ⟨q, rfl, prev_eq_link M h.symm⟩
      have h1 : (s.erase (.inr p)).card ≤ 1 := by
        refine card_le_one.2 fun w hw w' hw' ↦ ?_
        obtain ⟨q, rfl, hq₁, hq₂⟩ := hmem w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
        obtain ⟨q', rfl, hq₁', hq₂'⟩ := hmem w' (mem_of_mem_erase hw') (ne_of_mem_erase hw')
        rw [Use.ext M (hq₁.trans hq₁'.symm) (hq₂.trans hq₂'.symm)]
      have := pred_card_le_card_erase (s := s) (a := .inr p)
      omega

/-! ### Satisfying assignments of the BTN -/

/-- The extension of an assignment of `M` to the BTN: all copies and links carry the value of
their edge. -/
def ext (x : E → Bool) : M.Edge → Bool :=
  Sum.elim x (Sum.elim (fun p ↦ x p.1.1) fun p ↦ x p.1.1)

/-- On a satisfying assignment of the BTN, every copy and link carries the value of its edge. -/
theorem eq_ext_of_sat [Fintype E] {y : M.Edge → Bool} (hy : M.toBTN.Sat y) :
    y = M.ext (y ∘ .inl) := by
  have key : ∀ n (p : M.Use), p.1.2 = n →
      y (copy M p) = y (.inl p.1.1) ∧ y (link M p) = y (.inl p.1.1) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      obtain ⟨h₁, h₂⟩ := hy (.inr p)
      have : prev M p = .inl p.1.1 := by simp [prev, hp]
      rw [this] at h₁ h₂
      exact ⟨h₁, h₂⟩
    | succ n ih =>
      intro p hp
      obtain ⟨h₁, h₂⟩ := hy (.inr p)
      set q : M.Use := ⟨(p.1.1, p.1.2 - 1), by have := p.2; simp only; omega⟩
      have hprev : prev M p = link M q := by simp [prev, hp, q]
      have := (ih q (by simp [q, hp])).2
      rw [hprev, this] at h₁ h₂
      exact ⟨h₁, h₂⟩
  funext e'
  rcases e' with e | p | p
  · rfl
  · exact (key _ p rfl).1
  · exact (key _ p rfl).2

omit [DecidableEq V] in
theorem readVals_ext (v : V) (x : E → Bool) : M.readVals v (M.ext x) = x := by
  funext e
  unfold readVals
  split_ifs <;> rfl

theorem sat_ext_iff [Fintype E] {x : E → Bool} : M.toBTN.Sat (M.ext x) ↔ M.Sat x := by
  constructor
  · intro h v
    have := h (.inl v)
    simpa [toBTN, predB, readVals_ext] using this
  · rintro h (v | p)
    · simpa [toBTN, predB, readVals_ext] using h v
    · simp only [predB, Sum.elim_inr, copy, link, ext, Sum.elim_inl]
      unfold prev link
      split_ifs <;> exact ⟨rfl, rfl⟩

theorem sat_toBTN_iff [Fintype E] {y : M.Edge → Bool} :
    M.toBTN.Sat y ↔ M.Sat (y ∘ .inl) ∧ y = M.ext (y ∘ .inl) := by
  refine ⟨fun h ↦ ⟨?_, M.eq_ext_of_sat h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [← M.sat_ext_iff, ← M.eq_ext_of_sat h]
    exact h
  · rw [h₂]
    exact M.sat_ext_iff.2 h₁

/-! ### Size of the BTN -/

omit [DecidableEq V] in
theorem card_use [Finite E] : Nat.card M.Use = M.totalInc := by
  have := Fintype.ofFinite E
  have : Nat.card M.Use = ∑ e, (M.users e).card := by
    rw [Use, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun (e : E) (n : ℕ) ↦ n < (M.users e).card), Nat.card_sigma]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Nat.card_congr (Fin.equivSubtype).symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [this, totalInc]
  simp only [users, card_filter]
  rw [sum_comm]
  simp

theorem numEdges_toBTN [Fintype E] : M.toBTN.numEdges = Nat.card E + 2 * M.totalInc := by
  rw [BTN.numEdges, Nat.card_sum, Nat.card_sum, M.card_use]
  omega

theorem degree_toBTN [Fintype E] : M.toBTN.degree ≤ max M.maxInc 3 := by
  rw [BTN.degree_le_iff]
  rintro (v | p)
  · refine le_max_of_le_left ((card_image_le).trans ?_)
    rw [card_attach]
    exact M.card_inc_le_maxInc v
  · refine le_max_of_le_right ?_
    refine (card_insert_le _ _).trans ?_
    have := card_insert_le (link M p) {prev M p}
    simp only [card_singleton] at this
    omega

end Chain

end CNet

end ECDLog

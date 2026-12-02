import ECDLog.BTN.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# BTNs from scopes with endpoint certificates

`ECDLog.BTN.ofScopes` builds a BTN in which vertex `v` reads the bits `sc v s` for slots `s` of a
fixed finite type `S` (a slot with `sc v s = none` reads the constant `0`), and checks `P v` on
them. The "at most two endpoints" condition is certified by a function `ends` listing, for each
edge, at most two vertices that contain every vertex reading it.

The degree is at most `|S|`.
-/

namespace ECDLog

namespace BTN

open Finset

variable {V E S : Type*} [Fintype V] [Fintype E] [Fintype S] [DecidableEq E]

/-- The BTN where vertex `v` reads the bits `sc v s` (the constant `0` for `none`) and checks
`P v` on them. Every vertex reading `e` lies in `ends e`, a set of at most two vertices. -/
@[reducible]
def ofScopes (sc : V → S → Option E) (P : V → (S → Bool) → Prop) (ends : E → Finset V)
    (hends : ∀ e, (ends e).card ≤ 2) (hmem : ∀ v s e, sc v s = some e → v ∈ ends e) :
    BTN where
  V := V
  E := E
  inc v := univ.biUnion fun s ↦ (sc v s).toFinset
  pred v x := P v fun s ↦ (sc v s).elim false x
  pred_congr v x y h hx := by
    have : (fun s ↦ (sc v s).elim false x) = fun s ↦ (sc v s).elim false y := by
      funext s
      cases hs : sc v s with
      | none => rfl
      | some e => exact h e (mem_biUnion.2 ⟨s, mem_univ _, by simp [hs]⟩)
    exact this ▸ hx
  card_le_two e s hs := by
    refine (card_le_card fun v hv ↦ ?_).trans (hends e)
    obtain ⟨t, -, ht⟩ := mem_biUnion.1 (hs v hv)
    exact hmem v t e (by simpa using ht)

variable {sc : V → S → Option E} {P : V → (S → Bool) → Prop} {ends : E → Finset V}
  {hends : ∀ e, (ends e).card ≤ 2} {hmem : ∀ v s e, sc v s = some e → v ∈ ends e}

theorem sat_ofScopes {x : E → Bool} :
    (ofScopes sc P ends hends hmem).Sat x ↔ ∀ v, P v fun s ↦ (sc v s).elim false x :=
  Iff.rfl

theorem degree_ofScopes_le :
    (ofScopes sc P ends hends hmem).degree ≤ Fintype.card S := by
  refine (degree_le_iff _).2 fun v ↦ card_biUnion_le.trans ?_
  calc ∑ s, (sc v s).toFinset.card ≤ ∑ _s : S, 1 :=
        sum_le_sum fun s _ ↦ by cases sc v s <;> simp
    _ = Fintype.card S := by simp

/-- At most two endpoints, given as options. -/
theorem card_toFinset_union_le {α : Type*} [DecidableEq α] (a b : Option α) :
    (a.toFinset ∪ b.toFinset).card ≤ 2 :=
  (card_union_le _ _).trans <| by cases a <;> cases b <;> simp

end BTN

end ECDLog

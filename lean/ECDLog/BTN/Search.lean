import ECDLog.BTN.Multigraph
import ECDLog.BTN.Solver
import ECDLog.OracleProg
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp

/-!
# Finding and counting words with a contraction oracle

This file formalizes the combinatorial content of Lemma 1 (Finding a Word in the Language) of the
paper: a language encoded by a BTN can be searched and counted using contractions of networks with
the *same graph* in which some interface edges are fixed to given values.

Fixing an edge `e` to a bit `β` adds the constraint `x e = β` to the predicate of one endpoint
of `e`. This changes neither the incidence structure nor, hence, the number of edges or the
degree (`BTN.numEdges_restrict`, `BTN.degree_restrict`), so every network queried has the size
and degree of the original one. We do not model running time: the search procedure
`BTN.greedyWord` is a function of a contraction oracle, and it queries that oracle `m` times for
an `m`-bit interface.

## Main definitions

* `ECDLog.BTN.restrict`: fix the interface positions in `P` to the bits of `u`.
* `ECDLog.BTN.prefixCount`: the contraction with the first `i` interface bits fixed.
* `ECDLog.BTN.greedyWord`: bit-by-bit search through a prefix-count oracle.
* `ECDLog.BTN.IsMultigraph.endpointChoice`: in a multigraph every interface edge has an
  endpoint to fix it at.
* `ECDLog.BTN.searchWord`: the contraction search as a function: a word of `L`, or `none`.
* `ECDLog.BTN.searchProg`: the search as a program over solver queries.
* `ECDLog.BTN.sampleProb`: the probability that the sequential sampler outputs a word.

## Main results

* `ECDLog.BTN.sat_restrict`: satisfying assignments of the restricted network.
* `ECDLog.BTN.Encodes.restrict_inr`: fixing part of the interface encodes a section of `L`.
* `ECDLog.BTN.contract_restrict_insert`: `C(u) = C(u0) + C(u1)` (equation (2)).
* `ECDLog.BTN.Encodes.contract_restrict_pos_iff`: `C(u) > 0` iff some word of `L` extends `u`
  (equation (3)).
* `ECDLog.BTN.EncodesParsimoniously.contract_restrict_eq_ncard`: for parsimonious encodings,
  `C(u)` counts the words of `L` extending `u` (equation (10)).
* `ECDLog.BTN.Encodes.greedyWord_mem`: the greedy search finds a word of `L` whenever `L` is
  nonempty.
* `ECDLog.BTN.searchProg_queries`: the search makes at most `m + 1` queries, each with the
  edges of the original network, and admissible if it is.
* `ECDLog.BTN.searchProg_spec`: with any contraction solver, on an admissible network, the search
  returns a word of `L`, or `none` exactly when `L` is empty.
* `ECDLog.BTN.EncodesParsimoniously.sampleProb_of_mem`, `sampleProb_of_notMem`: for a
  parsimonious encoding, the sequential sampler is uniform on `L`.
-/

namespace ECDLog

namespace BTN

variable {I : Type*} (N : BTN)

/-- An *endpoint choice* for the edges `ι i`: a vertex incident to each interface edge. -/
structure EndpointChoice (ι : I ↪ N.E) where
  /-- The vertex that receives the constraint fixing the edge `ι i`. -/
  toFun : I → N.V
  /-- The chosen vertex is incident to the edge. -/
  mem_inc : ∀ i, ι i ∈ N.inc (toFun i)

variable {N}

variable {ι : I ↪ N.E} (ep : N.EndpointChoice ι)

/-- Fix the interface edges `ι i`, `i ∈ P`, to the bits `u i`, by adding the constraint
`x (ι i) = u i` to the predicate of the chosen endpoint of `ι i`. -/
@[reducible]
def restrict (P : Set I) (u : I → Bool) : BTN := { N with
  pred v x := N.pred v x ∧ ∀ i ∈ P, ep.toFun i = v → x (ι i) = u i
  pred_congr := by
    rintro v x y hxy ⟨hx, hP⟩
    refine ⟨N.pred_congr v x y hxy hx, fun i hi hv ↦ ?_⟩
    rw [← hxy _ (hv ▸ ep.mem_inc i)]
    exact hP i hi hv
}

theorem degree_restrict (P : Set I) (u : I → Bool) :
    (restrict ep P u).degree = N.degree :=
  rfl

theorem numEdges_restrict (P : Set I) (u : I → Bool) : (restrict ep P u).numEdges = N.numEdges :=
  rfl

theorem sat_restrict {P : Set I} {u : I → Bool} {x : N.E → Bool} :
    (restrict ep P u).Sat x ↔ N.Sat x ∧ ∀ i ∈ P, x (ι i) = u i := by
  refine ⟨fun h ↦ ⟨fun v ↦ (h v).1, fun i hi ↦ (h (ep.toFun i)).2 i hi rfl⟩, ?_⟩
  rintro ⟨hx, hP⟩ v
  exact ⟨hx v, fun i hi _ ↦ hP i hi⟩

theorem restrict_empty (u : I → Bool) {x : N.E → Bool} : (restrict ep ∅ u).Sat x ↔ N.Sat x := by
  simp [sat_restrict]

theorem contract_restrict_empty (u : I → Bool) : (restrict ep ∅ u).contract = N.contract := by
  simp only [contract, restrict_empty]

/-- The contraction of a restricted network counts the satisfying assignments that agree
with `u` on `P`. -/
theorem contract_restrict (P : Set I) (u : I → Bool) :
    (restrict ep P u).contract = Nat.card {x // N.Sat x ∧ ∀ i ∈ P, x (ι i) = u i} := by
  simp only [contract, sat_restrict]

/-- Equation (2): assignments are partitioned by the value of one more interface
bit. -/
theorem contract_restrict_insert [DecidableEq I] {P : Set I} {i : I} (hi : i ∉ P)
    (u : I → Bool) :
    (restrict ep P u).contract =
      (restrict ep (insert i P) (Function.update u i false)).contract +
        (restrict ep (insert i P) (Function.update u i true)).contract := by
  classical
  have key (β : Bool) {x : N.E → Bool} :
      (∀ j ∈ insert i P, x (ι j) = Function.update u i β j) ↔
        x (ι i) = β ∧ ∀ j ∈ P, x (ι j) = u j := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp, Function.update_self]
    refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
  simp only [contract, sat_restrict, Nat.card_eq_fintype_card, Fintype.card_subtype, key]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    cases h : x (ι i) <;> simp [h]
  · rw [Finset.disjoint_filter]
    intro x _ h0 h1
    simp [h0.2.1] at h1

namespace Encodes

variable {L : Set (I → Bool)}

/-- Equation (3): the restricted contraction is positive iff some word of
the language agrees with `u` on `P`. -/
theorem contract_restrict_pos_iff (h : N.Encodes ι L) (P : Set I) (u : I → Bool) :
    0 < (restrict ep P u).contract ↔ ∃ w ∈ L, ∀ i ∈ P, w i = u i := by
  rw [contract_restrict, Nat.card_pos_iff]
  simp only [and_iff_left (inferInstance : Finite _), nonempty_subtype, h.mem_iff]
  constructor
  · rintro ⟨x, hx, hP⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hP⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hP⟩
    exact ⟨x, hx, hP⟩

end Encodes

namespace EncodesParsimoniously

variable {L : Set (I → Bool)}

/-- Equation (10): for a parsimonious encoding, the restricted
contraction is the number of words of `L` that agree with `u` on `P`. -/
theorem contract_restrict_eq_ncard (h : N.EncodesParsimoniously ι L) (P : Set I)
    (u : I → Bool) :
    (restrict ep P u).contract = {w ∈ L | ∀ i ∈ P, w i = u i}.ncard := by
  have himage : {w ∈ L | ∀ i ∈ P, w i = u i} =
      (fun x ↦ x ∘ ι) '' {x | N.Sat x ∧ ∀ i ∈ P, x (ι i) = u i} := by
    ext w
    simp only [Set.mem_ofPred_eq, h.mem_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hP⟩
      exact ⟨x, ⟨hx, hP⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hP⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hP⟩
  rw [contract_restrict, himage, Set.InjOn.ncard_image, ← Nat.card_coe_set_eq]
  · rfl
  · exact h.injOn.mono fun x hx ↦ hx.1

end EncodesParsimoniously

/-! ### Endpoints of multigraph BTNs -/

theorem IsMultigraph.endpoints_nonempty {N : BTN}
    (h : N.IsMultigraph) (e : N.E) : (N.endpoints e).Nonempty :=
  Finset.card_pos.1 (by rw [← endpointCount, h e]; norm_num)

/-- In a multigraph BTN every edge has an endpoint, so every interface edge can be fixed. -/
noncomputable def IsMultigraph.endpointChoice {N : BTN}
    (h : N.IsMultigraph) (ι : I ↪ N.E) : N.EndpointChoice ι where
  toFun i := (h.endpoints_nonempty (ι i)).choose
  mem_inc i := N.mem_endpoints.1 (h.endpoints_nonempty (ι i)).choose_spec

/-- Reindexing the interface of an encoding along an equivalence. -/
theorem Encodes.reindex {J : Type*} {ι : I ↪ N.E} {L : Set (I → Bool)} (h : N.Encodes ι L)
    (e : J ≃ I) : N.Encodes (e.toEmbedding.trans ι) {w | w ∘ e.symm ∈ L} :=
  ⟨fun w ↦ by
    rw [Set.mem_ofPred_eq, h.mem_iff]
    constructor
    · rintro ⟨x, hx, hxw⟩
      refine ⟨x, hx, funext fun j ↦ ?_⟩
      simpa using congrFun hxw (e j)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, funext fun i ↦ by simp⟩⟩

/-- Fixing the second part of an interface: if `N` encodes `L` through `ι`, then `N` with the
edges `ι (inr j)` fixed to `t j` encodes, through the remaining interface, the words `w` with
`(w, t) ∈ L`. -/
theorem Encodes.restrict_inr {J : Type*} {ι : I ⊕ J ↪ N.E} {L : Set (I ⊕ J → Bool)}
    (h : N.Encodes ι L) (ep : N.EndpointChoice ι) (t : J → Bool) :
    (restrict ep (Set.range Sum.inr) (Sum.elim (fun _ ↦ false) t)).Encodes
      (Function.Embedding.inl.trans ι) {w | Sum.elim w t ∈ L} :=
  ⟨fun w ↦ by
    simp only [Set.mem_ofPred_eq, h.mem_iff, sat_restrict]
    constructor
    · rintro ⟨x, hx, hxw⟩
      refine ⟨x, ⟨hx, ?_⟩, funext fun i ↦ congrFun hxw (.inl i)⟩
      rintro _ ⟨j, rfl⟩
      exact congrFun hxw (.inr j)
    · rintro ⟨x, ⟨hx, hP⟩, rfl⟩
      refine ⟨x, hx, funext ?_⟩
      rintro (i | j)
      · rfl
      · exact hP _ ⟨j, rfl⟩⟩

/-- Fixing interface edges does not change the graph, so multigraphs stay multigraphs. -/
theorem IsMultigraph.restrict {ι : I ↪ N.E} (h : N.IsMultigraph)
    (ep : N.EndpointChoice ι) (P : Set I) (u : I → Bool) : (restrict ep P u).IsMultigraph :=
  h

/-! ### Prefix counts and greedy search -/

section Prefix

variable {m : ℕ} {ι : Fin m ↪ N.E} (ep : N.EndpointChoice ι)

/-- The prefix count `C(u)` of the paper: the contraction with the first `i` interface bits
fixed to those of `u`. -/
noncomputable def prefixCount (i : ℕ) (u : Fin m → Bool) : ℕ :=
  (restrict ep {j | j.val < i} u).contract

/-- The greedy bit-by-bit search of Lemma 1, through an oracle `C` where `C i u` is
meant to be the prefix count of `u` with its first `i` bits fixed (`ECDLog.BTN.prefixCount`).

`greedyWord C i` is the word after `i` steps: its first `i` bits have been chosen, and all later
bits are still `false` (`ECDLog.BTN.greedyWord_eq_false`). The search starts from the all-`false`
word. Step `i + 1` decides bit `i`: it keeps `false` if the prefix with bit `i` fixed to `false`
still has a positive count, `0 < C (i + 1) (greedyWord C i)`, and sets it to `true` otherwise.
Steps past the last bit (`m ≤ i`) change nothing, so `greedyWord C m` is the full word.

Only the oracle is consulted, once per bit: `m` queries in all. If the count of the empty prefix
is positive, every chosen prefix keeps a positive count (`ECDLog.BTN.prefixCount_greedyWord_pos`),
so the result lies in the encoded language (`ECDLog.BTN.Encodes.greedyWord_mem`). -/
def greedyWord (C : ℕ → (Fin m → Bool) → ℕ) : ℕ → Fin m → Bool
  | 0 => fun _ ↦ false
  | i + 1 =>
    if hi : i < m then
      if 0 < C (i + 1) (greedyWord C i) then greedyWord C i
      else Function.update (greedyWord C i) ⟨i, hi⟩ true
    else greedyWord C i

/-- The bits the greedy search has not reached yet are still `false`. -/
theorem greedyWord_eq_false (C : ℕ → (Fin m → Bool) → ℕ) :
    ∀ {i : ℕ} {j : Fin m}, i ≤ j.val → greedyWord C i j = false
  | 0, _, _ => rfl
  | i + 1, j, hj => by
    have ih : greedyWord C i j = false := greedyWord_eq_false C (by omega)
    simp only [greedyWord]
    split_ifs with hi
    · exact ih
    · have hne : j ≠ ⟨i, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h
        simp only at this
        omega
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

theorem prefixCount_zero (u : Fin m → Bool) : prefixCount ep 0 u = N.contract := by
  simp [prefixCount, contract_restrict_empty]

theorem prefixCount_succ {i : ℕ} (hi : i < m) (u : Fin m → Bool) :
    prefixCount ep i u =
      prefixCount ep (i + 1) (Function.update u ⟨i, hi⟩ false) +
        prefixCount ep (i + 1) (Function.update u ⟨i, hi⟩ true) := by
  have hset : {j : Fin m | j.val < i + 1} = insert ⟨i, hi⟩ {j | j.val < i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [prefixCount, prefixCount, prefixCount, hset]
  exact contract_restrict_insert ep (by simp) u

/-- The invariant of the greedy search: the chosen prefix has positive count. -/
theorem prefixCount_greedyWord_pos (h0 : 0 < N.contract) :
    ∀ i ≤ m, 0 < prefixCount ep i (greedyWord (prefixCount ep) i)
  | 0, _ => by rwa [prefixCount_zero]
  | i + 1, hi => by
    have ih := prefixCount_greedyWord_pos h0 i (by omega)
    have him : i < m := by omega
    -- bit `i` is still `false`, so fixing it to `false` leaves the word unchanged
    have hfix : Function.update (greedyWord (prefixCount ep) i) ⟨i, him⟩ false =
        greedyWord (prefixCount ep) i :=
      Function.update_eq_self_iff.2 (greedyWord_eq_false _ (i := i) (j := ⟨i, him⟩) le_rfl).symm
    rw [prefixCount_succ ep him, hfix] at ih
    simp only [greedyWord, him, dite_true]
    split_ifs with h
    · exact h
    · omega

/-- **Search** (first part of Lemma 1): if `N` encodes a nonempty language, the
greedy search through the prefix counts finds a word of the language. -/
theorem Encodes.greedyWord_mem {L : Set (Fin m → Bool)} (h : N.Encodes ι L)
    (hL : L.Nonempty) : greedyWord (prefixCount ep) m ∈ L := by
  have hpos := prefixCount_greedyWord_pos ep (h.contract_pos_iff.2 hL) m le_rfl
  obtain ⟨w, hw, hwu⟩ := (h.contract_restrict_pos_iff ep _ _).1 hpos
  convert hw
  ext j
  exact (hwu j j.isLt).symm

/-- **Emptiness test**: the language is empty iff the contraction vanishes. -/
theorem Encodes.eq_empty_iff {L : Set (Fin m → Bool)} (h : N.Encodes ι L) :
    L = ∅ ↔ N.contract = 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, ← h.contract_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-! ### The search as an oracle -/

/-- **The contraction search** of Lemma 1: `none` if the contraction vanishes,
otherwise the word found by the greedy search. -/
noncomputable def searchWord : Option (Fin m → Bool) :=
  if N.contract = 0 then none else some (greedyWord (prefixCount ep) m)

/-- The search only returns words of the language. -/
theorem Encodes.searchWord_mem {L : Set (Fin m → Bool)} (h : N.Encodes ι L)
    {w : Fin m → Bool} (hw : searchWord ep = some w) : w ∈ L := by
  unfold searchWord at hw
  split_ifs at hw with h0
  cases hw
  exact h.greedyWord_mem ep (h.contract_pos_iff.1 (Nat.pos_of_ne_zero h0))

/-- The search fails exactly when the language is empty. -/
theorem Encodes.searchWord_eq_none_iff {L : Set (Fin m → Bool)}
    (h : N.Encodes ι L) : searchWord ep = none ↔ L = ∅ := by
  rw [h.eq_empty_iff, searchWord]
  split_ifs with h0 <;> simp [h0]

private theorem admissible_restrict {D : ℕ → ℕ} (h : N.Admissible D)
    (P : Set (Fin m)) (word : Fin m → Bool) : (restrict ep P word).Admissible D :=
  ⟨h.isMultigraph.restrict ep P word, h.two_le, h.degree_le, h.card_V_le⟩

/-- Try extending the chosen prefix with `false`. If that fails, set the next bit to `true`. -/
private def searchStep (word : Fin m → Bool) (i : Fin m) : OracleProg BTN Bool (Fin m → Bool) := do
  let fixedBits : Set (Fin m) := {j | j.val < i.val + 1}
  let candidate := restrict ep fixedBits word
  let canKeepFalse ← OracleProg.ask candidate
  let nextWord := if canKeepFalse then word else Function.update word i true
  return nextWord

/-- Find a word by checking the full network, then trying false at each successive bit. -/
def searchProg : OracleProg BTN Bool (Option (Fin m → Bool)) := do
  let satisfiable ← OracleProg.ask N
  if !satisfiable then
    return none
  let mut word : Fin m → Bool := fun _ ↦ false
  for i in List.finRange m do
    word ← searchStep ep word i
  return some word

private theorem searchProg_eq :
    searchProg ep = (do
      let satisfiable ← OracleProg.ask N
      if !satisfiable then return none
      let word ← (List.finRange m).foldlM (searchStep ep) (fun _ ↦ false)
      return some word) := by
  have loop (bits : List (Fin m)) (word : Fin m → Bool) :
      (forIn bits word fun i w ↦
        (searchStep ep w i).bind fun next ↦ OracleProg.done (.yield next)) =
        bits.foldlM (searchStep ep) word := by
    induction bits generalizing word with
    | nil => rfl
    | cons i bits ih =>
      simp [List.forIn_cons, OracleProg.bind_assoc, ih]
  simp [searchProg, loop]

private theorem searchStep_queries (o : BTN → Bool) (word : Fin m → Bool) (i : Fin m) :
    (searchStep ep word i).queries o = [restrict ep {j | j.val < i.val + 1} word] := by
  simp [searchStep]

private theorem searchFold_queries {D : ℕ → ℕ} (o : BTN → Bool) (bits : List (Fin m))
    (word : Fin m → Bool) :
    ((bits.foldlM (searchStep ep) word).queries o).length = bits.length ∧
      ∀ X ∈ (bits.foldlM (searchStep ep) word).queries o,
        (N.Admissible D → X.Admissible D) ∧ X.numEdges = N.numEdges := by
  induction bits generalizing word with
  | nil => simp
  | cons i bits ih =>
    rw [List.foldlM_cons, OracleProg.bind_eq_bind, OracleProg.queries_bind, searchStep_queries]
    obtain ⟨hlen, hmem⟩ := ih ((searchStep ep word i).run o)
    refine ⟨by simp [hlen], ?_⟩
    intro X hX
    rcases List.mem_cons.1 hX with rfl | hX
    · exact ⟨fun h ↦ admissible_restrict ep h _ _, rfl⟩
    · exact hmem X hX

/-- The query bound and structural guarantees hold for every Boolean oracle. -/
theorem searchProg_queries {D : ℕ → ℕ} (o : BTN → Bool) :
    ((searchProg ep).queries o).length ≤ m + 1 ∧
      ∀ X ∈ (searchProg ep).queries o,
        (N.Admissible D → X.Admissible D) ∧ X.numEdges = N.numEdges := by
  have ⟨hlen, hmem⟩ := searchFold_queries ep (D := D) o (List.finRange m) (fun _ ↦ false)
  rw [searchProg_eq, OracleProg.bind_eq_bind, OracleProg.queries_bind, OracleProg.queries_ask,
    OracleProg.run_ask]
  cases h : o N with
  | false => simp
  | true => simpa [h, hlen] using hmem

/-! ### Correctness of decision search -/

private theorem searchFold_run {D : ℕ → ℕ} (S : ContractionSolver D)
    (hN : N.Admissible D) (k : ℕ) (hk : k ≤ m) :
    (((List.ofFn fun i : Fin k ↦ i.castLE hk).foldlM (searchStep ep)
      (fun _ ↦ false)).run S.decide) = greedyWord (prefixCount ep) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ_last, List.foldlM_append, OracleProg.bind_eq_bind, OracleProg.run_bind]
    have hk' : k < m := by omega
    have hprefix : (List.ofFn fun i : Fin k ↦ i.castSucc.castLE hk) =
        List.ofFn (fun i : Fin k ↦ i.castLE hk'.le) := rfl
    rw [hprefix, ih hk'.le]
    let word := greedyWord (prefixCount ep) k
    have hdec := S.decide_iff (restrict ep {j | j.val < k + 1} word)
      (admissible_restrict ep hN _ _)
    change S.decide (restrict ep {j | j.val < k + 1} word) = true ↔
      0 < prefixCount ep (k + 1) word at hdec
    have hlast : (Fin.last k).castLE hk = (⟨k, hk'⟩ : Fin m) := rfl
    simp only [hlast, List.foldlM_cons, List.foldlM_nil, searchStep,
      OracleProg.bind_eq_bind, OracleProg.run_bind, OracleProg.run_ask, OracleProg.pure_eq_done,
      OracleProg.run_done, greedyWord, hk', dite_true]
    exact if_congr hdec rfl rfl

/-- A solver run agrees with the exact-count search on admissible networks. -/
theorem searchProg_run {D : ℕ → ℕ} (S : ContractionSolver D) (hN : N.Admissible D) :
    (searchProg ep).run S.decide = searchWord ep := by
  have hfold := searchFold_run ep S hN m le_rfl
  change ((List.finRange m).foldlM (searchStep ep) (fun _ ↦ false)).run S.decide =
    greedyWord (prefixCount ep) m at hfold
  have hdec := S.decide_iff N hN
  rw [searchProg_eq]
  cases hb : S.decide N with
  | false =>
    have hzero : N.contract = 0 := by
      by_contra hn
      simpa [hb] using hdec.2 (Nat.pos_of_ne_zero hn)
    simp [hb, searchWord, hzero]
  | true =>
    have hpos := hdec.1 hb
    simp [hb, hfold, searchWord, Nat.ne_of_gt hpos]

/-- On admissible networks the search returns a word, or detects an empty language. -/
theorem searchProg_spec {D : ℕ → ℕ} (S : ContractionSolver D) {L : Set (Fin m → Bool)}
    (hL : N.Encodes ι L) (hN : N.Admissible D) :
    (∀ w, (searchProg ep).run S.decide = some w → w ∈ L) ∧
      ((searchProg ep).run S.decide = none ↔ L = ∅) := by
  rw [searchProg_run ep S hN]
  exact ⟨fun _ ↦ hL.searchWord_mem ep, hL.searchWord_eq_none_iff ep⟩

/-! ### Uniform sampling -/

/-- The probability that the sequential sampler of Lemma 1 outputs `w`: the product
of the conditional probabilities `C(w₁ ⋯ w_{i+1}) / C(w₁ ⋯ w_i)` of its bits (equation
equation (11)). -/
noncomputable def sampleProb (w : Fin m → Bool) : ℚ :=
  ∏ i ∈ Finset.range m, (prefixCount ep (i + 1) w : ℚ) / prefixCount ep i w

variable {L : Set (Fin m → Bool)}

theorem EncodesParsimoniously.prefixCount_eq_ncard (h : N.EncodesParsimoniously ι L) (i : ℕ)
    (u : Fin m → Bool) :
    prefixCount ep i u = {w ∈ L | ∀ j : Fin m, j.val < i → w j = u j}.ncard :=
  h.contract_restrict_eq_ncard ep _ u

theorem EncodesParsimoniously.prefixCount_pos (h : N.EncodesParsimoniously ι L) {w}
    (hw : w ∈ L) (i : ℕ) : 0 < prefixCount ep i w := by
  rw [h.prefixCount_eq_ncard ep]
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨w, hw, fun _ _ ↦ rfl⟩

theorem EncodesParsimoniously.prefixCount_last (h : N.EncodesParsimoniously ι L)
    (w : Fin m → Bool) : prefixCount ep m w = ({w} ∩ L : Set _).ncard := by
  rw [h.prefixCount_eq_ncard ep]
  congr 1
  ext w'
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hw', he⟩ ↦ ⟨funext fun j ↦ he j j.isLt, hw'⟩,
    fun ⟨he, hw'⟩ ↦ ⟨hw', fun j _ ↦ he ▸ rfl⟩⟩

theorem EncodesParsimoniously.prefixCount_zero_eq (h : N.EncodesParsimoniously ι L)
    (w : Fin m → Bool) : prefixCount ep 0 w = L.ncard := by
  rw [h.prefixCount_eq_ncard ep]
  congr 1
  ext w'
  simp

/-- **Uniform sampling** (last part of Lemma 1): for a parsimonious encoding, the
sequential sampler outputs every word of `L` with probability `1 / |L|`. -/
theorem EncodesParsimoniously.sampleProb_of_mem (h : N.EncodesParsimoniously ι L) {w}
    (hw : w ∈ L) : sampleProb ep w = 1 / L.ncard := by
  have hpos := h.prefixCount_pos ep hw
  have htel : ∀ n, ∏ i ∈ Finset.range n, (prefixCount ep (i + 1) w : ℚ) / prefixCount ep i w =
      prefixCount ep n w / prefixCount ep 0 w := by
    intro n
    induction n with
    | zero => simp [div_self (show (prefixCount ep 0 w : ℚ) ≠ 0 by exact_mod_cast (hpos 0).ne')]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have : (prefixCount ep n w : ℚ) ≠ 0 := by exact_mod_cast (hpos n).ne'
      field_simp
  rw [sampleProb, htel, h.prefixCount_last ep, h.prefixCount_zero_eq ep,
    Set.singleton_inter_of_mem hw, Set.ncard_singleton, Nat.cast_one]

/-- The sampler never outputs a word outside a nonempty `L`. -/
theorem EncodesParsimoniously.sampleProb_of_notMem (h : N.EncodesParsimoniously ι L) {w}
    (hw : w ∉ L) (hL : L.Nonempty) : sampleProb ep w = 0 := by
  obtain ⟨w₀, hw₀⟩ := hL
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (Subsingleton.elim w₀ w ▸ hw₀) hw
    · exact hm
  have hlast : prefixCount ep m w = 0 := by
    rw [h.prefixCount_last ep, Set.singleton_inter_eq_empty.2 hw, Set.ncard_empty]
  refine Finset.prod_eq_zero (i := m - 1) (by simp [hm]) ?_
  rw [Nat.sub_add_cancel hm, hlast, Nat.cast_zero, zero_div]

end Prefix

end BTN

end ECDLog

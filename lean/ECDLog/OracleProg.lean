/-!
# Oracle programs

The contraction search, the decomposition oracle built from it and the reduction of Theorem
Theorem 2 (Master theorem) are algorithms that call an oracle: the search calls a contraction solver
(Definition 2), the reduction calls a decomposition oracle. We write each of them as
an *oracle program*: a tree whose inner nodes are queries and whose leaves are results. A program
`p` has two readings against an oracle `o : Q → A`:

* `p.run o`, its result, and
* `p.queries o`, the queries it makes, in order.

Both readings are of the same program, so the number of oracle calls of an algorithm is a theorem
about the same definition as its correctness. The result depends on the oracle only through the
queries made (`OracleProg.run_congr`). Implementing every query by a program over a second
oracle (`OracleProg.subst`) gives a program over the second oracle with the same result
(`OracleProg.run_subst`), whose queries are those of the implementations, concatenated
(`OracleProg.queries_subst`).

Running time is not modelled: an oracle program has no cost apart from its queries.

## Main definitions

* `ECDLog.OracleProg Q A α`: a program that asks an oracle `Q → A` and returns an `α`; it is a
  monad, so programs are written in `do` notation.
* `ECDLog.OracleProg.ask`: ask the oracle once.
* `ECDLog.OracleProg.run`, `ECDLog.OracleProg.queries`: the result and the queries of a program
  against an oracle.
* `ECDLog.OracleProg.subst`: implement every query by a program over another oracle.

## Main results

* `ECDLog.OracleProg.run_congr`, `ECDLog.OracleProg.queries_congr`: two oracles that agree on
  the queries made give the same result and the same queries.
* `ECDLog.OracleProg.run_subst`, `ECDLog.OracleProg.queries_subst`,
  `ECDLog.OracleProg.length_queries_subst_le`: result and queries of a substituted program.

## Implementation notes

`OracleProg Q A` is the free monad on one operation `Q → A`. The constructors are called `done`
and `query`, not `pure` and `bind`: `pure` and `bind` are the operations of the `Monad`
instance, which `do` notation uses, and `done` and `query` describe the two kinds of nodes of the
tree. The query, answer and result types may live in different universes, so that the queries
can be networks bundled with their vertex and edge types.
-/

universe u v w w' w'' u' v'

namespace ECDLog

/-- A program that asks an oracle `Q → A` and returns a value of type `α`: it has either finished
with a result, or it asks the oracle a query and continues depending on the answer. -/
inductive OracleProg (Q : Type u) (A : Type v) (α : Type w) : Type (max u v w) where
  /-- The program has finished with result `a`. -/
  | done (a : α)
  /-- Ask the oracle `q`, then continue with `k` applied to the answer. -/
  | query (q : Q) (k : A → OracleProg Q A α)

namespace OracleProg

variable {Q : Type u} {A : Type v} {α : Type w}

/-- Run `p`, then `f a` on its result `a`: the bind of the monad `OracleProg Q A`. -/
protected def bind {β : Type w'} : OracleProg Q A α → (α → OracleProg Q A β) → OracleProg Q A β
  | done a, followUp => followUp a
  | query q rest, followUp => query q fun answer ↦ (rest answer).bind followUp

instance : Monad (OracleProg Q A) where
  pure := done
  bind := OracleProg.bind

/-- Ask the oracle `q` once and return its answer. -/
def ask (q : Q) : OracleProg Q A A :=
  query q done

/-- The result of `p` against the oracle `o`. -/
def run (o : Q → A) : OracleProg Q A α → α
  | done a => a
  | query q k => run o (k (o q))

/-- The queries `p` makes against the oracle `o`, in order. -/
def queries (o : Q → A) : OracleProg Q A α → List Q
  | done _ => []
  | query q k => q :: queries o (k (o q))

/-- Implement every query `q` by the program `f q` over another oracle `Q' → A'`. -/
def subst {Q' : Type u'} {A' : Type v'} (f : Q → OracleProg Q' A' A) :
    OracleProg Q A α → OracleProg Q' A' α
  | done a => done a
  | query q k => (f q).bind fun x ↦ subst f (k x)

/-! ### The monad -/

@[simp]
theorem pure_eq_done (a : α) : (pure a : OracleProg Q A α) = done a :=
  rfl

@[simp]
theorem bind_eq_bind {β : Type w} (p : OracleProg Q A α) (f : α → OracleProg Q A β) :
    p >>= f = p.bind f :=
  rfl

@[simp]
theorem map_eq_bind {β : Type w} (f : α → β) (p : OracleProg Q A α) :
    f <$> p = p.bind fun a ↦ done (f a) :=
  rfl

@[simp]
theorem done_bind {β : Type w'} (a : α) (f : α → OracleProg Q A β) : (done a).bind f = f a :=
  rfl

@[simp]
theorem query_bind {β : Type w'} (q : Q) (k : A → OracleProg Q A α)
    (f : α → OracleProg Q A β) : (query q k).bind f = query q fun x ↦ (k x).bind f :=
  rfl

theorem bind_done (p : OracleProg Q A α) : p.bind done = p := by
  induction p with
  | done a => rfl
  | query q k ih => simp only [query_bind, ih]

theorem bind_assoc {β : Type w'} {γ : Type w''} (p : OracleProg Q A α)
    (f : α → OracleProg Q A β) (g : β → OracleProg Q A γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | done a => rfl
  | query q k ih => simp only [query_bind, ih]

instance : LawfulMonad (OracleProg Q A) :=
  LawfulMonad.mk' _
    (id_map := fun p ↦ bind_done p)
    (pure_bind := fun _ _ ↦ rfl)
    (bind_assoc := fun p f g ↦ bind_assoc p f g)

/-! ### Result and queries -/

variable {o o' : Q → A}

@[simp]
theorem run_done (a : α) : (done a : OracleProg Q A α).run o = a :=
  rfl

@[simp]
theorem run_query (q : Q) (k : A → OracleProg Q A α) : (query q k).run o = (k (o q)).run o :=
  rfl

@[simp]
theorem queries_done (a : α) : (done a : OracleProg Q A α).queries o = [] :=
  rfl

@[simp]
theorem queries_query (q : Q) (k : A → OracleProg Q A α) :
    (query q k).queries o = q :: (k (o q)).queries o :=
  rfl

@[simp]
theorem run_ask (q : Q) : (ask q : OracleProg Q A A).run o = o q :=
  rfl

@[simp]
theorem queries_ask (q : Q) : (ask q : OracleProg Q A A).queries o = [q] :=
  rfl

@[simp]
theorem run_bind {β : Type w'} (p : OracleProg Q A α) (f : α → OracleProg Q A β) :
    (p.bind f).run o = (f (p.run o)).run o := by
  induction p with
  | done a => rfl
  | query q k ih => simp only [query_bind, run_query, ih]

@[simp]
theorem queries_bind {β : Type w'} (p : OracleProg Q A α) (f : α → OracleProg Q A β) :
    (p.bind f).queries o = p.queries o ++ (f (p.run o)).queries o := by
  induction p with
  | done a => rfl
  | query q k ih => simp only [query_bind, queries_query, run_query, ih, List.cons_append]

/-- The result depends on the oracle only through the queries made. -/
theorem run_congr {p : OracleProg Q A α} (h : ∀ q ∈ p.queries o, o q = o' q) :
    p.run o = p.run o' := by
  induction p with
  | done a => rfl
  | query q k ih =>
    rw [queries_query, List.forall_mem_cons] at h
    rw [run_query, run_query, ← h.1]
    exact ih (o q) h.2

/-- The queries depend on the oracle only through the queries made. -/
theorem queries_congr {p : OracleProg Q A α} (h : ∀ q ∈ p.queries o, o q = o' q) :
    p.queries o = p.queries o' := by
  induction p with
  | done a => rfl
  | query q k ih =>
    rw [queries_query, List.forall_mem_cons] at h
    rw [queries_query, queries_query, ← h.1, ih (o q) h.2]

/-! ### Substitution -/

variable {Q' : Type u'} {A' : Type v'} {o' : Q' → A'}

@[simp]
theorem subst_done (f : Q → OracleProg Q' A' A) (a : α) : (done a).subst f = done a :=
  rfl

@[simp]
theorem subst_query (f : Q → OracleProg Q' A' A) (q : Q) (k : A → OracleProg Q A α) :
    (query q k).subst f = (f q).bind fun x ↦ (k x).subst f :=
  rfl

/-- Running a substituted program is running the program against the oracle that runs `f q`. -/
@[simp]
theorem run_subst (f : Q → OracleProg Q' A' A) (p : OracleProg Q A α) :
    (p.subst f).run o' = p.run fun q ↦ (f q).run o' := by
  induction p with
  | done a => rfl
  | query q k ih => simp only [subst_query, run_bind, run_query, ih]

/-- The queries of a substituted program are those of the implementations `f q`, for the
queries `q` of the program, in order. -/
theorem queries_subst (f : Q → OracleProg Q' A' A) (p : OracleProg Q A α) :
    (p.subst f).queries o' =
      (p.queries fun q ↦ (f q).run o').flatMap fun q ↦ (f q).queries o' := by
  induction p with
  | done a => rfl
  | query q k ih => simp only [subst_query, queries_bind, queries_query, ih,
      List.flatMap_cons]

/-- If every implementation makes at most `n` queries, the substituted program makes at most
`n` times as many queries as the program. -/
theorem length_queries_subst_le {f : Q → OracleProg Q' A' A} {n : Nat}
    (hf : ∀ q, ((f q).queries o').length ≤ n) (p : OracleProg Q A α) :
    ((p.subst f).queries o').length ≤ (p.queries fun q ↦ (f q).run o').length * n := by
  rw [queries_subst]
  induction (p.queries fun q ↦ (f q).run o') with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (hf q)

end OracleProg

end ECDLog

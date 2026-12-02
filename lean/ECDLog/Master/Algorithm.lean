import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ECDLog.Master.Basic
import ECDLog.OracleProg
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Lemmas

/-!
# The algorithm of the master theorem

Figure 7 of the paper, apart from the decomposition search: the parameters,
collecting relations (Step 2), the relation matrix and a primitive integer kernel vector (Steps 3
and 4, Lemma 12 without the Smith normal form), the extraction (Step 5), and one
trial as a program over decomposition queries.

## Main definitions

* `ECDLog.Master.L₀`, `ECDLog.Master.threshold`, `ECDLog.Master.L`,
  `ECDLog.Master.relationCount`, `ECDLog.Master.budget`: the parameters `L₀`, `τ`, `L`, `K₀` and
  `B` of Section 5.1.3.
* `ECDLog.Master.collectRel`: Step 2, collecting `K₀` relations from at most `B` targets.
* `ECDLog.Master.columns`, `ECDLog.Master.relationMatrix`: Step 3, the relation matrix.
* `ECDLog.Master.primitiveKernel`: Step 4, a primitive integer kernel vector.
* `ECDLog.Master.extract`: Step 5.
* `ECDLog.Master.trial`: one trial, as a program over decomposition queries.

## Main results

* `ECDLog.Master.L_bounds`: `L₀ ≤ L < L₀ + 1`.
* `ECDLog.Master.exists_primitive_dependency`: a matrix with more rows than columns has a
  primitive integer left-kernel vector (Lemma 12, existence only).
* `ECDLog.Master.trial_queries_le`: a trial makes at most one decomposition query per target.
-/

/-! ## Trial parameters for the master theorem -/

namespace ECDLog.Master

/-- The required lower bound on the expected factor-base size. -/
noncomputable def L₀ (n m : ℕ) : ℝ :=
  max ((n : ℝ) ^ (1 / (m : ℝ))) (10 * m)

/-- The affine-hash threshold. -/
noncomputable def threshold (n m h : ℕ) : ℕ :=
  ⌈(h : ℝ) * L₀ n m / n⌉₊

/-- The expected size of one factor base. -/
noncomputable def L (n m h : ℕ) : ℝ :=
  (n : ℝ) * threshold n m h / h

/-- The number of relations to collect in one trial. -/
noncomputable def relationCount (n m h : ℕ) : ℕ :=
  ⌊10 * m * L n m h⌋₊ + 1

/-- The maximum number of targets tried in one trial. -/
noncomputable def budget (n m h : ℕ) : ℕ :=
  20 * relationCount n m h

theorem threshold_le {n m h : ℕ} (hL : L₀ n m ≤ n) : threshold n m h ≤ h := by
  apply Nat.ceil_le.2
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').2
  exact mul_le_mul_of_nonneg_left hL (by positivity)

theorem L_bounds {n m h : ℕ} (hn : 0 < n) (hnh : n ≤ h) :
    L₀ n m ≤ L n m h ∧ L n m h < L₀ n m + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < h := by exact_mod_cast hn.trans_le hnh
  have hnh' : (n : ℝ) ≤ h := by exact_mod_cast hnh
  have hnonneg : 0 ≤ L₀ n m := le_trans (by positivity) (le_max_right _ _)
  have hceil := Nat.le_ceil ((h : ℝ) * L₀ n m / n)
  have hceil' := Nat.ceil_lt_add_one (a := (h : ℝ) * L₀ n m / n) (by positivity)
  change (h : ℝ) * L₀ n m / n ≤ threshold n m h at hceil
  change (threshold n m h : ℝ) < (h : ℝ) * L₀ n m / n + 1 at hceil'
  have hupper : (threshold n m h : ℝ) * n < h * L₀ n m + n := by
    apply (lt_div_iff₀ hn').1
    rwa [add_div, div_self hn'.ne']
  have hlow := (div_le_iff₀ hn').mp hceil
  unfold L
  constructor
  · apply (le_div_iff₀ hh').2
    simpa only [mul_comm] using hlow
  · apply (div_lt_iff₀ hh').2
    nlinarith [hupper]

theorem relationCount_pos (n m h : ℕ) : 0 < relationCount n m h := by
  simp [relationCount]

end ECDLog.Master

/-! ## Collecting relations in a master theorem trial -/

namespace ECDLog.Master

variable {G : Type*} [AddCommMonoid G] {m r : ℕ}

/-- A stored relation, with the two coefficients used to generate its target. -/
structure Relation (G : Type*) (m r : ℕ) where
  u : ZMod r
  v : ZMod r
  summands : Fin m → G

/-- The target represented by one pair of coefficients. -/
def relationTarget (P Q : G) (u v : ZMod r) : G :=
  u.val • P + v.val • Q

/-- Try the targets in order and stop as soon as the requested number of relations is collected. -/
def collectRel (P Q : G) :
    ℕ → List (ZMod r × ZMod r) →
      OracleProg G (Option (Fin m → G)) (Option (List (Relation G m r)))
  | 0, _ => return some []
  | _ + 1, [] => return none
  | k + 1, (u, v) :: attempts => do
    match ← OracleProg.ask (relationTarget P Q u v) with
    | none => collectRel P Q (k + 1) attempts
    | some summands =>
      let some rest ← collectRel P Q k attempts | return none
      return some (⟨u, v, summands⟩ :: rest)

theorem collectRel_queries_le (P Q : G) (dec : G → Option (Fin m → G))
    (k : ℕ) (attempts : List (ZMod r × ZMod r)) :
    ((collectRel P Q k attempts).queries dec).length ≤ attempts.length := by
  induction attempts generalizing k with
  | nil => cases k <;> simp [collectRel]
  | cons uv attempts ih =>
    rcases uv with ⟨u, v⟩
    cases k with
    | zero => simp [collectRel]
    | succ k =>
      cases hd : dec (relationTarget P Q u v) with
      | none => simpa [collectRel, hd] using ih (k + 1)
      | some A =>
        cases hr : (collectRel P Q k attempts).run dec <;>
          simpa [collectRel, hd, hr] using ih k

/-- Successful collection returns the requested number of relations, each justified by an answer. -/
theorem collectRel_spec (P Q : G) (dec : G → Option (Fin m → G)) (k : ℕ)
    (attempts : List (ZMod r × ZMod r)) {rels : List (Relation G m r)}
    (h : (collectRel P Q k attempts).run dec = some rels) :
    rels.length = k ∧ ∀ rel ∈ rels,
      dec (relationTarget P Q rel.u rel.v) = some rel.summands := by
  induction attempts generalizing k rels with
  | nil => cases k <;> simp_all [collectRel]
  | cons uv attempts ih =>
    rcases uv with ⟨u, v⟩
    cases k with
    | zero => simp_all [collectRel]
    | succ k =>
      cases hd : dec (relationTarget P Q u v) with
      | none => exact ih (k + 1) (by simpa [collectRel, hd] using h)
      | some A =>
        cases hr : (collectRel P Q k attempts).run dec with
        | none => simp [collectRel, hd, hr] at h
        | some rest =>
          have hrels : ⟨u, v, A⟩ :: rest = rels := by simpa [collectRel, hd, hr] using h
          subst rels
          obtain ⟨hlen, hs⟩ := ih k hr
          refine ⟨by simp [hlen], ?_⟩
          intro rel hrel
          rcases List.mem_cons.1 hrel with rfl | hrel
          · exact hd
          · exact hs rel hrel

end ECDLog.Master

/-! ## Primitive integer dependencies of the relation matrix -/

namespace ECDLog.Master

/-- More rows than columns: a nontrivial linear dependency among the rows exists (Step 3). -/
theorem exists_dependency {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] (M : ι → κ → K)
    (h : Fintype.card κ < Fintype.card ι) :
    ∃ c : ι → K, c ≠ 0 ∧ ∀ k, ∑ j, c j * M j k = 0 := by
  have hni : ¬LinearIndependent K M := fun hli ↦ by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hni
  refine ⟨g, fun h ↦ hi (by simp [h]), fun k ↦ ?_⟩
  simpa [Finset.sum_apply] using congrFun hg k

private theorem exists_integer_dependency {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℤ) (h : Fintype.card J < Fintype.card I) :
    ∃ c : I → ℤ, c ≠ 0 ∧ ∀ j, ∑ i, c i * M i j = 0 := by
  classical
  obtain ⟨q, hq, hM⟩ := exists_dependency (K := ℚ) (fun i j ↦ (M i j : ℚ)) h
  let d : ℕ := ∏ i, (q i).den
  have hd : (d : ℚ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.2 (fun i _ ↦ (q i).den_ne_zero)
  let c : I → ℤ := fun i ↦ (q i).num * (d / (q i).den : ℕ)
  have hc (i : I) : (c i : ℚ) = (d : ℚ) * q i := by
    have hdiv : (q i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have heq : ((d / (q i).den : ℕ) : ℚ) * (q i).den = d := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    change (((q i).num * (d / (q i).den : ℕ) : ℤ) : ℚ) = _
    simp only [Int.cast_mul, Int.cast_natCast]
    calc
      _ = (d : ℚ) * ((q i).num / (q i).den) := by
        rw [← mul_div_assoc]
        apply (eq_div_iff (by exact_mod_cast (q i).den_ne_zero)).2
        rw [mul_assoc, heq, mul_comm]
      _ = _ := by rw [Rat.num_div_den]
  refine ⟨c, ?_, ?_⟩
  · intro hz
    apply hq
    funext i
    have hi := hc i
    rw [hz] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hd
  · intro j
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hc, mul_assoc, ← Finset.mul_sum, hM, mul_zero]

/-- When there are more rows than columns, an integer left-kernel vector can be made primitive. -/
theorem exists_primitive_dependency {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℤ) (h : Fintype.card J < Fintype.card I) :
    ∃ c : I → ℤ, Finset.univ.gcd c = 1 ∧ ∀ j, ∑ i, c i * M i j = 0 := by
  classical
  obtain ⟨c, hnonzero, hM⟩ := exists_integer_dependency M h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hnonzero
  have hg : Finset.univ.gcd c ≠ 0 := fun hz ↦
    hi (Finset.gcd_eq_zero_iff.1 hz i (Finset.mem_univ i))
  obtain ⟨v, hv, hprim⟩ := Finset.extract_gcd c ⟨i, Finset.mem_univ i⟩
  refine ⟨v, hprim, fun j ↦ ?_⟩
  have hj := hM j
  have heq (k : I) : c k = Finset.univ.gcd c * v k := hv k (Finset.mem_univ k)
  simp_rw [heq, mul_assoc, ← Finset.mul_sum] at hj
  exact (mul_eq_zero.mp hj).resolve_left hg

end ECDLog.Master

/-! ## A trial of the master theorem -/

namespace ECDLog.Master

variable {G : Type} [AddCommMonoid G] {m r : ℕ}

/-- The slot and summand pairs that occur in the stored relations. -/
noncomputable def columns (rels : List (Relation G m r)) : Finset (Fin m × G) :=
  open Classical in
  Finset.univ.image fun p : Fin rels.length × Fin m ↦ (p.2, rels[p.1].summands p.2)

/-- The relation matrix has a one where the row contains the column's summand in its slot. -/
noncomputable def relationMatrix (rels : List (Relation G m r)) :
    Fin rels.length → columns rels → ℤ :=
  open Classical in
  fun i c ↦ if rels[i].summands c.val.1 = c.val.2 then 1 else 0

/-- Choose a primitive integral dependency of the rows, given that the matrix is tall. -/
noncomputable def primitiveKernel {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℤ) (h : Fintype.card J < Fintype.card I) : I → ℤ :=
  (exists_primitive_dependency M h).choose

/-- Combine the stored coefficients and extract a logarithm when the denominator is a unit. -/
def extract {I : Type*} [Fintype I]
    (c : I → ℤ) (u v : I → ZMod r) : Option (ZMod r) :=
  let U := ∑ i, (c i : ZMod r) * u i
  let V := ∑ i, (c i : ZMod r) * v i
  if V * V⁻¹ = 1 then
    some (-U * V⁻¹)
  else
    none

/-- Run one trial using a decomposition oracle for the chosen seed. -/
noncomputable def trial (P Q : G) (k : ℕ) (attempts : List (ZMod r × ZMod r)) :
    OracleProg G (Option (Fin m → G)) (Option (ZMod r)) := do
  let some rels ← collectRel (m := m) P Q k attempts | return none
  if h : (columns rels).card < rels.length then
    let c := primitiveKernel (relationMatrix rels) (by simpa using h)
    return extract c (fun i ↦ rels[i].u) (fun i ↦ rels[i].v)
  else
    return none

theorem trial_queries_le (P Q : G) (dec : G → Option (Fin m → G))
    (k : ℕ) (attempts : List (ZMod r × ZMod r)) :
    ((trial P Q k attempts).queries dec).length ≤ attempts.length := by
  have h := collectRel_queries_le P Q dec k attempts
  simp only [trial, OracleProg.bind_eq_bind, OracleProg.queries_bind]
  cases hr : (collectRel P Q k attempts).run dec with
  | none => simpa [hr] using h
  | some rels =>
    by_cases hc : (columns rels).card < rels.length <;> simpa [hr, hc] using h

theorem primitiveKernel_spec {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℤ) (h : Fintype.card J < Fintype.card I) :
    Finset.univ.gcd (primitiveKernel M h) = 1 ∧
      ∀ j, ∑ i, primitiveKernel M h i * M i j = 0 :=
  (exists_primitive_dependency M h).choose_spec

end ECDLog.Master

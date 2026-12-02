import ECDLog.Master.Algorithm
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Ideal.Operations
import ECDLog.Master.TrialCorrectness

/-!
# Extraction succeeds for a `φ(r)/r` fraction of the coefficients

Lemma 13: for a primitive integer vector `λ`, the sum `Σ λ_k v_k` is a unit of
`ℤ/r` for exactly a `φ(r)/r` fraction of the vectors `v`. The kernel vector depends on the
targets only, so the count applies to the trial with its targets held fixed.
-/

/-! ## Uniform residues from primitive integer coefficients -/

namespace ECDLog.Master

open Finset

open Function in
/-- Spreading coefficients along an injection: `Σ_j (extend ι c 0) j · v j = Σ_i c i · v (ι i)`. -/
theorem sum_extend_mul {R : Type*} [CommSemiring R] {K T : ℕ} {ι : Fin K → Fin T}
    (hι : Injective ι) (c : Fin K → R) (v : Fin T → R) :
    ∑ j, extend ι c 0 j * v j = ∑ i, c i * v (ι i) := by
  classical
  symm
  calc ∑ i, c i * v (ι i) = ∑ i, extend ι c 0 (ι i) * v (ι i) := by
        simp only [hι.extend_apply]
    _ = ∑ j ∈ univ.image ι, extend ι c 0 j * v j :=
        (sum_image (s := univ) (f := fun j ↦ extend ι c 0 j * v j)
          fun a _ b _ h ↦ hι h).symm
    _ = ∑ j, extend ι c 0 j * v j := by
        refine sum_subset (subset_univ _) fun j _ hj ↦ ?_
        rw [extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hj (mem_image.2 ⟨a, mem_univ _, ha⟩)]
        simp

/-- For primitive coefficients, the fraction of residue vectors giving a unit is
`Nat.totient r / r`. The equality is stated without division. -/
theorem card_isUnit_sum_mul {I : Type*} [Fintype I] {r : ℕ} [NeZero r]
    (c : I → ℤ) (hc : univ.gcd c = 1) :
    r * Nat.card {v : I → ZMod r // IsUnit (∑ i, (c i : ZMod r) * v i)} =
      Nat.totient r * Nat.card (I → ZMod r) := by
  classical
  have hgcd (s : Finset I) : s.gcd c ∈ Ideal.span (Set.range c) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [gcd_insert, ← Int.coe_gcd, Int.gcd_eq_gcd_ab]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ Ideal.mem_span_range_self)
        (Ideal.mul_mem_right _ _ ih)
  have hone : (1 : ℤ) ∈ Ideal.span (Set.range c) := hc ▸ hgcd univ
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hone
  let form : (I → ZMod r) →+ ZMod r :=
    { toFun := fun v ↦ ∑ i, (c i : ZMod r) * v i
      map_zero' := by simp
      map_add' := fun v w ↦ by simp [mul_add, sum_add_distrib] }
  have hsurj (a : ZMod r) : a ∈ Set.range form := by
    refine ⟨fun i ↦ a * (b i : ZMod r), ?_⟩
    have hcoeff : ∑ i, (c i : ZMod r) * (b i : ZMod r) = 1 := by
      have hcast := congrArg (Int.castRingHom (ZMod r)) hb
      simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom, mul_comm] using hcast
    change ∑ i, (c i : ZMod r) * (a * (b i : ZMod r)) = a
    simp_rw [mul_left_comm (↑(c _) : ZMod r) a]
    rw [← mul_sum, hcoeff, mul_one]
  let k := #{v : I → ZMod r | form v = 0}
  have hfiber (a : ZMod r) : #{v : I → ZMod r | form v = a} = k :=
    AddMonoidHom.card_fiber_eq_of_mem_range form (hsurj a) (hsurj 0)
  have hall : Fintype.card (I → ZMod r) = r * k := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := form) (t := univ) (by simp)]
    simp [hfiber, ZMod.card]
  have hunits : #{a : ZMod r | IsUnit a} = Nat.totient r := by
    rw [← Fintype.card_subtype, ← ZMod.card_units_eq_totient r]
    exact Fintype.card_congr
      { toFun := fun a ↦ a.prop.unit
        invFun := fun a ↦ ⟨a, a.isUnit⟩
        left_inv := fun a ↦ Subtype.ext a.prop.unit_spec
        right_inv := fun a ↦ Units.ext a.isUnit.unit_spec }
  have hunitVectors : #{v : I → ZMod r | IsUnit (form v)} = Nat.totient r * k := by
    rw [card_eq_sum_card_fiberwise (f := form) (t := univ.filter IsUnit)
      (fun v hv ↦ by simpa using hv)]
    calc
      _ = ∑ a ∈ univ.filter IsUnit, #{v : I → ZMod r | form v = a} := by
        refine sum_congr rfl fun a ha ↦ ?_
        congr 1
        ext v
        have hua := (mem_filter.1 ha).2
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hv ↦ hv.2, fun hv ↦ ⟨hv ▸ hua, hv⟩⟩
      _ = _ := by simp [hfiber, hunits]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card, hall]
  change r * #{v : I → ZMod r | IsUnit (form v)} = _
  rw [hunitVectors]
  ac_rfl

/-- The same unit fraction holds when the coefficients are applied only at distinct
positions of a larger residue vector. -/
theorem card_isUnit_sum_mul_selected {K B r : ℕ} [NeZero r] {ι : Fin K → Fin B}
    (hι : Function.Injective ι) (c : Fin K → ℤ) (hc : univ.gcd c = 1) :
    r * Nat.card {v : Fin B → ZMod r // IsUnit (∑ i, (c i : ZMod r) * v (ι i))} =
      Nat.totient r * Nat.card (Fin B → ZMod r) := by
  classical
  let C : Fin B → ℤ := Function.extend ι c 0
  have hdiv : univ.gcd C ∣ univ.gcd c := by
    apply Finset.dvd_gcd
    intro i _
    have hi : univ.gcd C ∣ C (ι i) := Finset.gcd_dvd (mem_univ _)
    simpa only [C, hι.extend_apply] using hi
  have hunit : IsUnit (univ.gcd C) := isUnit_iff_dvd_one.2 (hc ▸ hdiv)
  have hprim : univ.gcd C = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact hunit
  have hcast (j : Fin B) :
      (C j : ZMod r) = Function.extend ι (fun i ↦ (c i : ZMod r)) 0 j := by
    by_cases hj : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [C, hι.extend_apply]
    · dsimp only [C]
      rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
      simp
  have hsum (v : Fin B → ZMod r) :
      ∑ j, (C j : ZMod r) * v j = ∑ i, (c i : ZMod r) * v (ι i) := by
    simp_rw [hcast]
    exact sum_extend_mul hι _ v
  simpa only [hsum] using card_isUnit_sum_mul (r := r) C hprim

end ECDLog.Master

/-! ## Relation selection with the targets held fixed -/

namespace ECDLog.Master

variable {G : Type} [AddCommGroup G] {m r : ℕ}

/-- Select the first `k` answered targets, keeping their labels and decompositions. -/
def selectRows {I : Type} (dec : G → Option (Fin m → G)) :
    ℕ → List (I × G) → Option (List (I × (Fin m → G)))
  | 0, _ => return []
  | _ + 1, [] => none
  | k + 1, (i, R) :: targets => do
    match dec R with
    | none => selectRows dec (k + 1) targets
    | some A =>
      let rest ← selectRows dec k targets
      return (i, A) :: rest

/-- Attach the sampled coefficients to a list of selected rows. -/
abbrev attachCoefficients {I : Type} (u v : I → ZMod r) (rows : List (I × (Fin m → G))) :
    List (Relation G m r) :=
  rows.map fun row ↦ ⟨u row.1, v row.1, row.2⟩

/-- For fixed target residues, the selected rows and their order are independent of the
second coefficients. Those coefficients only affect the values attached to the rows. -/
theorem collectRel_fixedTargets [NeZero r] {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P) (dec : G → Option (Fin m → G))
    {B : ℕ} (k : ℕ) (t v : Fin B → ZMod r) :
    (collectRel P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec =
      (selectRows dec k (List.ofFn fun i ↦ (i, (t i).val • P))).map
        (attachCoefficients (fun i ↦ t i - v i * ξ) v) := by
  have heq (i : Fin B) : relationTarget P Q (t i - v i * ξ) (v i) = (t i).val • P := by
    rw [relationTarget_eq hP hQ, sub_add_cancel]
  simp only [List.ofFn_eq_map]
  generalize List.finRange B = indices
  induction indices generalizing k with
  | nil => cases k <;> simp [collectRel, selectRows, attachCoefficients]
  | cons i indices ih =>
    cases k with
    | zero => simp [collectRel, selectRows, attachCoefficients]
    | succ k =>
      cases hd : dec ((t i).val • P) with
      | none => simpa [collectRel, selectRows, heq, hd] using ih (k + 1)
      | some A =>
        have hrec := ih k
        cases hr : selectRows dec k (indices.map fun j ↦ (j, (t j).val • P)) <;>
          simp [collectRel, selectRows, heq, hd, hrec, hr, attachCoefficients]

omit [AddCommGroup G] in
/-- The selected labels form a sublist of the input labels. -/
theorem selectRows_sublist {I : Type} (dec : G → Option (Fin m → G)) (k : ℕ)
    (targets : List (I × G)) {rows : List (I × (Fin m → G))}
    (hr : selectRows dec k targets = some rows) :
    (rows.map Prod.fst).Sublist (targets.map Prod.fst) := by
  induction targets generalizing k rows with
  | nil => cases k <;> simp_all [selectRows]
  | cons target targets ih =>
    rcases target with ⟨i, R⟩
    cases k with
    | zero => simp_all [selectRows]
    | succ k =>
      cases hd : dec R with
      | none => exact (ih (k + 1) (by simpa [selectRows, hd] using hr)).cons _
      | some A =>
        cases hs : selectRows dec k targets with
        | none => simp [selectRows, hd, hs] at hr
        | some rest =>
          have heq : (i, A) :: rest = rows := by simpa [selectRows, hd, hs] using hr
          subst rows
          exact (ih k hs).cons_cons _

/-- In the target vector used by a trial, each selected row has a distinct input position. -/
theorem selectRows_index_injective (P : G) (dec : G → Option (Fin m → G)) {B : ℕ}
    (k : ℕ) (t : Fin B → ZMod r) {rows : List (Fin B × (Fin m → G))}
    (hr : selectRows dec k (List.ofFn fun i ↦ (i, (t i).val • P)) = some rows) :
    Function.Injective (fun j : Fin rows.length ↦ rows[j].1) := by
  have hs := selectRows_sublist dec k _ hr
  have hn : ((List.ofFn fun i : Fin B ↦ (i, (t i).val • P)).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_finRange _
  have hrows := hs.nodup hn
  intro i j hij
  apply Fin.ext
  exact hrows.eq_of_getElem_eq (by simp) (by simp) (by simpa using hij)

omit [AddCommGroup G] in
private theorem attach_summands {I : Type} (rows : List (I × (Fin m → G)))
    (u v : I → ZMod r) (j : ℕ) (hj : j < (attachCoefficients u v rows).length) :
    (attachCoefficients u v rows)[j].summands =
      (rows[j]'(by simpa only [attachCoefficients, List.length_map] using hj)).2 := by
  exact congrArg Relation.summands (List.getElem_map _ (h := hj))

omit [AddCommGroup G] in
/-- Changing the sampled coefficients leaves the set of columns unchanged on fixed rows. -/
theorem columns_fixedRows {I : Type} (rows : List (I × (Fin m → G)))
    (u v u' v' : I → ZMod r) :
    columns (attachCoefficients u v rows) = columns (attachCoefficients u' v' rows) := by
  classical
  have hsubset (a b c d : I → ZMod r) :
      columns (attachCoefficients a b rows) ⊆ columns (attachCoefficients c d rows) := by
    intro col hcol
    obtain ⟨⟨j, i⟩, _, hj⟩ := Finset.mem_image.1 hcol
    have hj' : j.val < (attachCoefficients c d rows).length := by
      simpa only [attachCoefficients, List.length_map] using j.isLt
    refine Finset.mem_image.2 ⟨(⟨j.val, hj'⟩, i), Finset.mem_univ _, ?_⟩
    change (i, ((attachCoefficients c d rows)[j.val]'hj').summands i) = col
    change (i, ((attachCoefficients a b rows)[j.val]'j.isLt).summands i) = col at hj
    rw [attach_summands] at hj ⊢
    exact hj
  exact Finset.Subset.antisymm (hsubset u v u' v') (hsubset u' v' u v)

omit [AddCommGroup G] in
/-- The matrix entries on fixed rows are determined by the summands. -/
theorem relationMatrix_fixedRows {I : Type} (rows : List (I × (Fin m → G)))
    (u v : I → ZMod r) (i : Fin rows.length)
    (col : columns (attachCoefficients u v rows)) :
    relationMatrix (attachCoefficients u v rows)
        (Fin.cast (by simp only [attachCoefficients, List.length_map]) i) col =
      (open Classical in if rows[i].2 col.val.1 = col.val.2 then 1 else 0) := by
  classical
  have hi : i.val < (attachCoefficients u v rows).length := by
    simpa only [attachCoefficients, List.length_map] using i.isLt
  change (if ((attachCoefficients u v rows)[i.val]'hi).summands col.val.1 = col.val.2
    then 1 else 0) = _
  rw [attach_summands]
  rfl

omit [AddCommGroup G] in
/-- Fixing the rows fixes the chosen primitive dependency, independently of sampled
coefficients attached to those rows. -/
theorem primitiveKernel_fixedRows {I : Type} (rows : List (I × (Fin m → G)))
    (u v u' v' : I → ZMod r)
    (h : Fintype.card (columns (attachCoefficients u v rows)) <
      Fintype.card (Fin (attachCoefficients u v rows).length))
    (h' : Fintype.card (columns (attachCoefficients u' v' rows)) <
      Fintype.card (Fin (attachCoefficients u' v' rows).length))
    (i : Fin rows.length) :
    primitiveKernel (relationMatrix (attachCoefficients u v rows)) h
        (Fin.cast (by simp only [attachCoefficients, List.length_map]) i) =
      primitiveKernel (relationMatrix (attachCoefficients u' v' rows)) h'
        (Fin.cast (by simp only [attachCoefficients, List.length_map]) i) := by
  have kernel_congr {A B A' B' : Type} [fA : Fintype A] [fB : Fintype B]
      [fA' : Fintype A'] [fB' : Fintype B'] (eA : A = A') (eB : B = B')
      (M : A → B → ℤ) (M' : A' → B' → ℤ)
      (hM : ∀ a b, M a b = M' (cast eA a) (cast eB b))
      (hn : Fintype.card B < Fintype.card A) (hn' : Fintype.card B' < Fintype.card A')
      (a : A) :
      primitiveKernel M hn a = primitiveKernel M' hn' (cast eA a) := by
    subst A'
    subst B'
    cases Subsingleton.elim fA fA'
    cases Subsingleton.elim fB fB'
    have he : M = M' := funext fun a ↦ funext fun b ↦ hM a b
    subst M'
    rfl
  have hlen : (attachCoefficients u v rows).length = (attachCoefficients u' v' rows).length := by
    simp only [attachCoefficients, List.length_map]
  have hcols := columns_fixedRows rows u v u' v'
  have fin_cast_val {a b : ℕ} (e : a = b) (j : Fin a) :
      (cast (congrArg Fin e) j).val = j.val := by
    subst b
    rfl
  have col_cast_val {C C' : Finset (Fin m × G)} (e : C = C') (c : C) :
      (cast (congrArg (fun s : Finset (Fin m × G) ↦ ↥s) e) c).val = c.val := by
    subst C'
    rfl
  let a : Fin (attachCoefficients u v rows).length :=
    Fin.cast (by simp only [attachCoefficients, List.length_map]) i
  have he := kernel_congr (congrArg Fin hlen) (congrArg (fun s : Finset (Fin m × G) ↦ ↥s) hcols)
    (relationMatrix (attachCoefficients u v rows))
    (relationMatrix (attachCoefficients u' v' rows))
    (by
      intro j col
      let j₀ : Fin rows.length := Fin.cast (by simp only [attachCoefficients, List.length_map]) j
      have h₁ := relationMatrix_fixedRows rows u v j₀ col
      have h₂ := relationMatrix_fixedRows rows u' v' j₀
        (cast (congrArg (fun s : Finset (Fin m × G) ↦ ↥s) hcols) col)
      rw [show Fin.cast _ j₀ = j from Fin.ext rfl] at h₁
      rw [show Fin.cast _ j₀ = cast (congrArg Fin hlen) j from
        Fin.ext (fin_cast_val hlen j).symm, col_cast_val hcols col] at h₂
      exact h₁.trans h₂.symm)
    h h' a
  rw [show cast (congrArg Fin hlen) a = Fin.cast _ i from Fin.ext (fin_cast_val hlen a)] at he
  exact he

end ECDLog.Master

/-! ## The success rate of a trial with fixed targets -/

namespace ECDLog.Master

open Finset

variable {G : Type} [AddCommGroup G] {m r : ℕ}

/-- Over the second coefficients, a fixed list of targets that reaches extraction succeeds on
exactly a `Nat.totient r / r` fraction of the vectors. -/
theorem card_trial_success_fixedTargets [NeZero r] {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P) (dec : G → Option (Fin m → G))
    (hdec : ∀ R A, dec R = some A → ∑ i, A i = R)
    {B : ℕ} (k : ℕ) (t : Fin B → ZMod r)
    {rows : List (Fin B × (Fin m → G))}
    (hrows : selectRows dec k (List.ofFn fun i ↦ (i, (t i).val • P)) = some rows)
    (hcols : (columns (attachCoefficients (0 : Fin B → ZMod r) 0 rows)).card < rows.length) :
    r * Nat.card {v : Fin B → ZMod r //
      (trial P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec = some ξ} =
      Nat.totient r * Nat.card (Fin B → ZMod r) := by
  classical
  let base := attachCoefficients (0 : Fin B → ZMod r) 0 rows
  have hbase : Fintype.card (columns base) < Fintype.card (Fin base.length) := by
    simpa only [base, Fintype.card_coe, Fintype.card_fin, attachCoefficients, List.length_map]
      using hcols
  let c := primitiveKernel (relationMatrix base) hbase
  have hc := (primitiveKernel_spec (relationMatrix base) hbase).1
  have hlen0 : base.length = rows.length := by
    simp only [base, attachCoefficients, List.length_map]
  let index (i : Fin base.length) : Fin B :=
    (rows.get (Fin.cast hlen0 i)).1
  have hinj : Function.Injective index :=
    (selectRows_index_injective P dec k t hrows).comp (Fin.cast_injective hlen0)
  have htrial (v : Fin B → ZMod r) :
      ((trial P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec = some ξ) ↔
        IsUnit (∑ i, (c i : ZMod r) * v (index i)) := by
    let u (i : Fin B) := t i - v i * ξ
    let rels := attachCoefficients u v rows
    have hcollect :
        (collectRel P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec = some rels := by
      rw [collectRel_fixedTargets hP hQ, hrows]
      rfl
    have hcolEq : columns rels = columns base := columns_fixedRows rows u v 0 0
    have hlen : rels.length = base.length := by
      simp only [rels, base, attachCoefficients, List.length_map]
    have hguard : (columns rels).card < rels.length := by
      rw [hcolEq, hlen]
      simpa only [Fintype.card_coe, Fintype.card_fin] using hbase
    have hmatrix : Fintype.card (columns rels) < Fintype.card (Fin rels.length) := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using hguard
    let kernel := primitiveKernel (relationMatrix rels) hmatrix
    have hsum : (∑ i, (kernel i : ZMod r) * rels[i].v) = ∑ i, (c i : ZMod r) * v (index i) := by
      apply sum_equiv (finCongr hlen)
      · simp
      · intro i _
        let j : Fin rows.length :=
          Fin.cast (by simp only [rels, attachCoefficients, List.length_map]) i
        have hker := primitiveKernel_fixedRows rows u v 0 0 hmatrix hbase j
        rw [show Fin.cast _ j = i from Fin.ext rfl,
          show Fin.cast _ j = finCongr hlen i from Fin.ext rfl] at hker
        have hv : rels[i].v = v (index (finCongr hlen i)) := by
          exact congrArg Relation.v (List.getElem_map
            (fun row : Fin B × (Fin m → G) ↦ (⟨u row.1, v row.1, row.2⟩ : Relation G m r))
            (h := i.isLt))
        change (kernel i : ZMod r) * rels[i].v =
          (c (finCongr hlen i) : ZMod r) * v (index (finCongr hlen i))
        rw [hv]
        exact congrArg (fun z : ℤ ↦ (z : ZMod r) * v (index (finCongr hlen i))) hker
    let result := (trial P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec
    have hresult : result = extract kernel (fun i ↦ rels[i].u) (fun i ↦ rels[i].v) := by
      simp [result, trial, hcollect, hguard, kernel]
    have hunit : result.isSome ↔ IsUnit (∑ i, (c i : ZMod r) * v (index i)) := by
      rw [hresult]
      simp only [extract]
      rw [← hsum]
      split_ifs with hinv
      · simpa using (isUnit_iff_exists_inv.mpr ⟨_, hinv⟩)
      · simpa using (fun h ↦ hinv (ZMod.mul_inv_of_unit _ h))
    change result = some ξ ↔ _
    rw [← hunit]
    constructor
    · intro he
      simp [he]
    · intro he
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 he
      have hξ := trial_sound hP hQ hdec hx
      exact hx.trans (congrArg some hξ)
  have he :
      {v : Fin B → ZMod r |
        (trial P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec = some ξ} =
        {v | IsUnit (∑ i, (c i : ZMod r) * v (index i))} := Set.ext htrial
  change r * Nat.card ↥{v : Fin B → ZMod r |
    (trial P Q k (List.ofFn fun i ↦ (t i - v i * ξ, v i))).run dec = some ξ} = _
  rw [he]
  exact card_isUnit_sum_mul_selected hinj c hc

end ECDLog.Master

import ECDLog.Master.Algorithm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Soundness of the master theorem trial

The correctness part of Lemma 13 (Extraction) of the paper: if every decomposition the oracle
returns sums to its target, the stored relations combine to `[U] P + [V] Q = 0`, so a trial never
returns a wrong logarithm.

## Main results

* `ECDLog.Master.trial_sound`: a trial that returns `x` returns the logarithm of `Q`.
-/

namespace ECDLog.Master

open Finset

variable {G : Type} [AddCommGroup G] {m r : ℕ}

private theorem sum_zsmul_eq_zero {rels : List (Relation G m r)} {c : Fin rels.length → ℤ}
    (hc : ∀ j, ∑ i, c i * relationMatrix rels i j = 0) :
    ∑ i, c i • ∑ j, rels[i].summands j = (0 : G) := by
  classical
  simp_rw [smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image fun i : Fin rels.length ↦
      rels[i].summands j) (g := fun i ↦ rels[i].summands j)
      fun i _ ↦ mem_image_of_mem _ (mem_univ i)]
  refine sum_eq_zero fun A hA ↦ ?_
  obtain ⟨i, -, hi⟩ := mem_image.1 hA
  have hcol : (j, A) ∈ columns rels := by
    apply mem_image.2
    exact ⟨(i, j), mem_univ _, Prod.ext rfl hi⟩
  have hcoeff := hc ⟨(j, A), hcol⟩
  have hsum : ∑ i ∈ univ with rels[i].summands j = A, c i • rels[i].summands j =
      (∑ i ∈ univ with rels[i].summands j = A, c i) • A := by
    rw [sum_smul]
    exact sum_congr rfl fun k hk ↦ by rw [(mem_filter.1 hk).2]
  rw [hsum, sum_filter]
  simp only [relationMatrix, mul_ite, mul_one, mul_zero] at hcoeff
  rw [hcoeff, zero_smul]

private def residueHom (P : G) (hP : addOrderOf P = r) : ZMod r →+ G :=
  ZMod.lift r
    ⟨zmultiplesHom G P, by simp [zmultiplesHom, ← hP]⟩

private theorem residueHom_injective (P : G) (hP : addOrderOf P = r) :
    Function.Injective (residueHom P hP) := by
  apply (ZMod.lift_injective r).2
  intro k hk
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd k r).2
  exact hP ▸ addOrderOf_dvd_iff_zsmul_eq_zero.2 hk

private theorem residueHom_apply [NeZero r] (P : G) (hP : addOrderOf P = r) (a : ZMod r) :
    residueHom P hP a = a.val • P := by
  calc
    residueHom P hP a = residueHom P hP ((a.val : ℤ) : ZMod r) := congrArg _ (by simp)
    _ = a.val • P := by
      rw [residueHom, ZMod.lift_coe]
      exact natCast_zsmul P a.val

/-- The residues give distinct multiples of an element of order `r`. -/
theorem residue_nsmul_injective [NeZero r] (P : G) (hP : addOrderOf P = r) :
    Function.Injective (fun a : ZMod r ↦ a.val • P) := by
  intro a b hab
  apply residueHom_injective P hP
  simpa only [residueHom_apply] using hab

/-- Express a trial target as a multiple of the base element. -/
theorem relationTarget_eq [NeZero r] {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P) (u v : ZMod r) :
    relationTarget P Q u v = (u + v * ξ).val • P := by
  let f := residueHom P hP
  have hv : f (v * ξ) = v.val • Q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val v, ← nsmul_eq_mul]
    rw [map_nsmul, residueHom_apply, hQ]
  rw [← residueHom_apply P hP, map_add]
  change relationTarget P Q u v = f u + f (v * ξ)
  rw [residueHom_apply, hv]
  rfl

private theorem extract_sound [NeZero r] {I : Type} [Fintype I]
    {P Q : G} {ξ x : ZMod r} (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (c : I → ℤ) (u v : I → ZMod r)
    (hz : ∑ i, c i • relationTarget P Q (u i) (v i) = 0)
    (hx : extract c u v = some x) : x = ξ := by
  let f := residueHom P hP
  have hf : Function.Injective f := residueHom_injective P hP
  have hval (a : ZMod r) : f a = a.val • P := residueHom_apply P hP a
  have hmul (a : ZMod r) : f (a * ξ) = a.val • Q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← nsmul_eq_mul]
    rw [map_nsmul, hval ξ, hQ]
  have htarget (i : I) : f (u i + v i * ξ) = relationTarget P Q (u i) (v i) := by
    rw [map_add, hval (u i), hmul]
    rfl
  have hzero : (∑ i, (c i : ZMod r) * u i) + (∑ i, (c i : ZMod r) * v i) * ξ = 0 := by
    apply hf
    rw [map_zero, sum_mul, ← sum_add_distrib, map_sum]
    simp_rw [mul_assoc, ← mul_add, ← zsmul_eq_mul, map_zsmul, htarget]
    exact hz
  unfold extract at hx
  dsimp only at hx
  split_ifs at hx with hinv
  cases hx
  rw [← eq_neg_of_add_eq_zero_right hzero, mul_right_comm, hinv, one_mul]

/-- If every decomposition answer sums to its target, a successful trial returns the logarithm. -/
theorem trial_sound [NeZero r] {P Q : G} {ξ x : ZMod r} (hP : addOrderOf P = r)
    (hQ : Q = ξ.val • P) {dec : G → Option (Fin m → G)}
    (hdec : ∀ R A, dec R = some A → ∑ j, A j = R)
    {k : ℕ} {attempts : List (ZMod r × ZMod r)}
    (hx : (trial P Q k attempts).run dec = some x) : x = ξ := by
  simp only [trial, OracleProg.bind_eq_bind, OracleProg.run_bind] at hx
  cases hr : (collectRel P Q k attempts).run dec with
  | none => simp [hr] at hx
  | some rels =>
    by_cases hc : (columns rels).card < rels.length
    · have hquery := (collectRel_spec P Q dec k attempts hr).2
      have hrel (i : Fin rels.length) :
          (∑ j, rels[i].summands j) = relationTarget P Q rels[i].u rels[i].v :=
        hdec _ _ (hquery _ (List.getElem_mem _))
      let c := primitiveKernel (relationMatrix rels) (by simpa using hc)
      have hkernel := (primitiveKernel_spec (relationMatrix rels) (by simpa using hc)).2
      have hz := sum_zsmul_eq_zero hkernel
      simp_rw [hrel] at hz
      apply extract_sound hP hQ c _ _ hz
      simpa [hr, hc, c] using hx
    · simp [hr, hc] at hx

end ECDLog.Master

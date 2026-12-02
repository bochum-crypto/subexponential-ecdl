import ECDLog.Master.Algorithm
import ECDLog.Master.TrialCorrectness
import ECDLog.Master.Basic
import ECDLog.Master.Tail
import ECDLog.Master.Extraction
import ECDLog.Master.Coverage
import ECDLog.Master.Reduction

/-!
# Success of one trial

Lemma 14: with any decomposition oracle, a trial returns the logarithm on
at least a `φ(r)/(10 r)` fraction of its coins. Good seeds decompose many targets and have small
factor bases (Markov's inequality); for those, enough targets decompose (Chebyshev's inequality),
and the extraction succeeds on a `φ(r)/r` fraction.
-/

/-! ## Reaching the extraction step of a master trial -/

namespace ECDLog.Master

open Finset

variable {G : Type} [AddCommGroup G] {ℓ m h r : ℕ}

/-- The residues whose targets admit a decomposition for this oracle and seed. -/
noncomputable def answeringResidues [NeZero r] (P : G) (dec : G → Option (Fin m → G)) :
    Finset (ZMod r) :=
  univ.filter fun a ↦ (dec (a.val • P)).isSome

/-- Seeds with enough answering residues and with at most ten times the expected total size. -/
noncomputable def goodSeeds [Fintype G] [NeZero r] [Fact h.Prime] {rep : G → Fin ℓ → Bool}
    {n : ℕ} (O : DecompOracle rep m h (threshold n m h)) (P : G) : Finset (Seed m h) :=
  open Classical in
  univ.filter fun σ ↦ r ≤ 5 * (answeringResidues (r := r) P (O.dec σ)).card ∧
    (factorBaseSize rep σ (threshold n m h) : ℝ) ≤ 10 * (m * L n m h)

/-- An average answering fraction of at least two fifths gives at least three twentieths
good seeds. -/
theorem le_card_goodSeeds [Fintype G] [NeZero r] [Fact h.Prime] {rep : G → Fin ℓ → Bool}
    {n : ℕ} (O : DecompOracle rep m h (threshold n m h)) (P : G)
    (hn : Fintype.card G = n) (hτ : threshold n m h ≤ h) (hM : 0 < (m : ℝ) * L n m h)
    (hcoverage : 2 / 5 * r * Fintype.card (Seed m h) ≤
      ∑ σ : Seed m h, ((answeringResidues (r := r) P (O.dec σ)).card : ℝ)) :
    (3 / 20 : ℝ) * Fintype.card (Seed m h) ≤ (goodSeeds (r := r) O P).card := by
  classical
  let g (σ : Seed m h) : ℝ := (answeringResidues (r := r) P (O.dec σ)).card
  let N (σ : Seed m h) : ℝ := factorBaseSize rep σ (threshold n m h)
  let M : ℝ := m * L n m h
  let plentiful := univ.filter fun σ ↦ r ≤ 5 * (answeringResidues (r := r) P (O.dec σ)).card
  let oversized := (univ : Finset (Seed m h)).filter fun σ ↦ 10 * M < N σ
  have hPlentiful : (Fintype.card (Seed m h) : ℝ) ≤ 4 * plentiful.card := by
    have hg (σ : Seed m h) : g σ ≤ r := by
      have hc := card_le_univ (answeringResidues (r := r) P (O.dec σ))
      rw [ZMod.card] at hc
      change ((answeringResidues (r := r) P (O.dec σ)).card : ℝ) ≤ r
      exact_mod_cast hc
    have hs := card_le_four_mul_filter g (fun _ ↦ by positivity) hg hcoverage
    have he : univ.filter (fun σ ↦ (r : ℝ) ≤ 5 * g σ) = plentiful := by
      ext σ
      simp only [plentiful, mem_filter, mem_univ, true_and, g]
      exact_mod_cast Iff.rfl
    rwa [he] at hs
  have hmean : ∑ σ, N σ = M * Fintype.card (Seed m h) := by
    have hh : (0 : ℝ) < h := by exact_mod_cast (Fact.out : Nat.Prime h).pos
    have hs := sum_factorBaseSize (m := m) rep hτ
    rw [hn] at hs
    have hs' := congrArg (fun x : ℕ ↦ (x : ℝ)) hs
    push_cast at hs'
    unfold M L
    field_simp [hh.ne']
    linear_combination hs'
  have hOversized : (oversized.card : ℝ) * 10 ≤ Fintype.card (Seed m h) := by
    have hbound : (oversized.card : ℝ) * (10 * M) ≤ ∑ σ, N σ := by
      calc
        _ = ∑ _σ ∈ oversized, 10 * M := by simp
        _ ≤ ∑ σ ∈ oversized, N σ := sum_le_sum fun σ hσ ↦
          le_of_lt (mem_filter.1 hσ).2
        _ ≤ ∑ σ, N σ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
    rw [hmean] at hbound
    apply le_of_mul_le_mul_right _ hM
    linarith only [hbound]
  have hpartition : plentiful.card ≤ (goodSeeds (r := r) O P).card + oversized.card := by
    have hsub : plentiful ⊆ goodSeeds (r := r) O P ∪ oversized := by
      intro σ hs
      by_cases hc : N σ ≤ 10 * M
      · exact mem_union.2 (Or.inl (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2, hc⟩))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨mem_univ _, lt_of_not_ge hc⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hpartition' : (plentiful.card : ℝ) ≤
      (goodSeeds (r := r) O P).card + oversized.card := by exact_mod_cast hpartition
  linarith

/-- With enough answers among the supplied targets, collection succeeds. -/
theorem collectRel_isSome_iff (P Q : G) (dec : G → Option (Fin m → G))
    (k : ℕ) (attempts : List (ZMod r × ZMod r)) :
    ((collectRel P Q k attempts).run dec).isSome ↔
      k ≤ (attempts.filter fun uv ↦ (dec (relationTarget P Q uv.1 uv.2)).isSome).length := by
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
        have h := ih k
        cases hr : (collectRel P Q k attempts).run dec <;> simpa [collectRel, hd, hr] using h

/-- At most the combined factor-base size can occur as columns of collected relations. -/
theorem columns_card_le_factorBaseSize [Finite G] {rep : G → Fin ℓ → Bool} {τ : ℕ}
    (O : DecompOracle rep m h τ) (σ : Seed m h) (P Q : G) {k : ℕ}
    {attempts : List (ZMod r × ZMod r)} {rels : List (Relation G m r)}
    (hr : (collectRel P Q k attempts).run (O.dec σ) = some rels) :
    (columns rels).card ≤ factorBaseSize rep σ τ := by
  classical
  let := Fintype.ofFinite G
  let bases (i : Fin m) := univ.filter fun A : G ↦ A ∈ factorBase rep (σ i) τ
  let tagged := univ.sigma bases
  have hcard : tagged.card = factorBaseSize rep σ τ := by
    rw [card_sigma, factorBaseSize]
    apply sum_congr rfl
    intro i _
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext A
    simp [bases]
  rw [← hcard]
  let e : Fin m × G ↪ Sigma (fun _ : Fin m ↦ G) :=
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p q hpq ↦ by cases p; cases q; cases hpq; rfl⟩
  rw [← card_map e]
  apply card_le_card
  intro p hp
  obtain ⟨⟨i, A⟩, hsrc, rfl⟩ := mem_map.1 hp
  obtain ⟨⟨j, a⟩, -, heq⟩ := mem_image.1 hsrc
  cases heq
  have hdec := (collectRel_spec P Q (O.dec σ) k attempts hr).2 _ (List.getElem_mem j.isLt)
  exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (O.sound σ _ _ hdec).1 a⟩⟩

/-- In a non-small group, the column check passes if the seed meets the size cutoff. -/
theorem columns_lt_of_good_size [Finite G] {rep : G → Fin ℓ → Bool} {n : ℕ}
    (O : DecompOracle rep m h (threshold n m h)) (σ : Seed m h) (P Q : G)
    {attempts : List (ZMod r × ZMod r)} {rels : List (Relation G m r)}
    (hsize : (factorBaseSize rep σ (threshold n m h) : ℝ) ≤ 10 * m * L n m h)
    (hr : (collectRel P Q (relationCount n m h) attempts).run (O.dec σ) = some rels) :
    (columns rels).card < rels.length := by
  have hcols := columns_card_le_factorBaseSize O σ P Q hr
  rw [(collectRel_spec P Q (O.dec σ) _ attempts hr).1]
  have hf : factorBaseSize rep σ (threshold n m h) ≤ ⌊10 * m * L n m h⌋₊ :=
    Nat.le_floor hsize
  exact Nat.lt_succ_of_le (hcols.trans hf)

/-- For an answering fraction of at least one fifth and a quota of at least four,
at most one quarter of the length `20k` residue lists miss the quota. -/
theorem card_insufficient_hits_le [NeZero r] (P : G) (dec : G → Option (Fin m → G))
    {k : ℕ} (hk : 4 ≤ k) (hgood : r ≤ 5 * (answeringResidues (r := r) P dec).card) :
    4 * (#{w : Fin (20 * k) → ZMod r |
      (univ.filter fun j ↦ w j ∈ answeringResidues P dec).card < k} : ℝ) ≤
      (r : ℝ) ^ (20 * k) := by
  classical
  let Y := answeringResidues (r := r) P dec
  have hgood' : r ≤ 5 * Y.card := hgood
  have hT : 2 * k * Fintype.card (ZMod r) ≤ (20 * k) * Y.card := by
    rw [ZMod.card]
    calc
      _ ≤ 2 * k * (5 * Y.card) := Nat.mul_le_mul_left _ hgood'
      _ = 10 * (k * Y.card) := by ring
      _ ≤ 20 * (k * Y.card) := Nat.mul_le_mul_right _ (by decide)
      _ = (20 * k) * Y.card := by ring
  have h := card_hits_lt_mul_le Y hT
  rw [ZMod.card, pow_succ] at h
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hy : (r : ℝ) ≤ 5 * Y.card := by exact_mod_cast hgood'
  let F : ℝ := (#{w : Fin (20 * k) → ZMod r | (univ.filter fun j ↦ w j ∈ Y).card < k} : ℝ)
  change F * ((↑(20 * k) : ℝ) * Y.card) ≤ 4 * ((r : ℝ) ^ (20 * k) * r) at h
  have hmul : (16 * (r : ℝ)) ≤ (↑(20 * k) : ℝ) * Y.card := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show (0 : ℝ) ≤ Y.card by positivity)]
  apply (le_of_mul_le_mul_right _ hr')
  change (4 * F) * r ≤ (r : ℝ) ^ (20 * k) * r
  have hF : 0 ≤ F := by positivity
  have hbound := (mul_le_mul_of_nonneg_left hmul hF).trans h
  linarith only [hbound]

/-- Fixing the second coefficients, at most a quarter of choices of the first coefficients
miss the relation quota on a seed whose answering fraction is at least one fifth. -/
theorem card_collectRel_failure_le [NeZero r] {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P) (dec : G → Option (Fin m → G))
    {k : ℕ} (hk : 4 ≤ k) (hgood : r ≤ 5 * (answeringResidues (r := r) P dec).card)
    (v : Fin (20 * k) → ZMod r) :
    4 * (#{u : Fin (20 * k) → ZMod r |
      (collectRel P Q k (List.ofFn fun j ↦ (u j, v j))).run dec = none} : ℝ) ≤
      (r : ℝ) ^ (20 * k) := by
  classical
  let Y := answeringResidues (r := r) P dec
  let e : (Fin (20 * k) → ZMod r) ≃ (Fin (20 * k) → ZMod r) :=
    Equiv.addRight (fun j ↦ v j * ξ)
  have hcount {α : Type} (p : α → Bool) :
      ∀ {n : ℕ} (f : Fin n → α), ((List.ofFn f).filter p).length =
        #{j | p (f j)} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro f
      rw [List.ofFn_succ, card_filter, Fin.sum_univ_succ, ← card_filter, ← ih]
      cases hp : p (f 0) <;> simp [hp, Nat.add_comm]
  have hcard := card_equiv e
    (s := univ.filter fun u ↦ (collectRel P Q k (List.ofFn fun j ↦ (u j, v j))).run dec = none)
    (t := univ.filter fun w ↦ (univ.filter fun j ↦ w j ∈ Y).card < k) (by
      intro u
      simp only [mem_filter, mem_univ, true_and]
      rw [← Option.not_isSome_iff_eq_none, collectRel_isSome_iff, not_le,
        hcount (fun uv : ZMod r × ZMod r ↦ (dec (relationTarget P Q uv.1 uv.2)).isSome)
          (fun j ↦ (u j, v j))]
      simp only [Y, answeringResidues, mem_filter, mem_univ, true_and, e, Equiv.coe_addRight,
        Pi.add_apply, relationTarget_eq hP hQ])
  rw [hcard]
  exact card_insufficient_hits_le P dec hk hgood

/-- On a good seed, at least three quarters of the first-coefficient vectors fill the
actual trial's relation quota, for every fixed second-coefficient vector. -/
theorem card_trial_collect_failure_le [Fintype G] [NeZero r] [Fact h.Prime]
    {rep : G → Fin ℓ → Bool} {n : ℕ} {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (O : DecompOracle rep m h (threshold n m h)) {σ : Seed m h}
    (hσ : σ ∈ goodSeeds (r := r) O P) (hm : 0 < m) (hL : L₀ n m ≤ L n m h)
    (v : Fin (budget n m h) → ZMod r) :
    4 * (#{u : Fin (budget n m h) → ZMod r |
      (collectRel P Q (relationCount n m h) (List.ofFn fun j ↦ (u j, v j))).run
        (O.dec σ) = none} : ℝ) ≤ (r : ℝ) ^ budget n m h := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL' : (10 : ℝ) ≤ L n m h := by
    have hmin : 10 * (m : ℝ) ≤ L₀ n m := le_max_right _ _
    linarith
  have hk : 4 ≤ relationCount n m h := by
    have hfloor : 3 ≤ ⌊10 * m * L n m h⌋₊ := by
      apply Nat.le_floor
      norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hL')]
    exact Nat.succ_le_succ hfloor
  have hanswer : r ≤ 5 * (answeringResidues P (O.dec σ)).card := (mem_filter.1 hσ).2.1
  exact card_collectRel_failure_le hP hQ (O.dec σ) hk hanswer v

end ECDLog.Master

/-! ## Coverage for the good seeds -/

namespace ECDLog.Master

open Finset

variable {E : Type} [AddCommGroup E] [Fintype E] {ℓ m s τ : ℕ}

omit [AddCommGroup E] in
private theorem card_le_bitWords {rep : E → Fin ℓ → Bool} (hrep : Function.Injective rep) :
    Fintype.card E ≤ 2 ^ ℓ := by
  rw [← Fintype.card_bool, ← Fintype.card_fin ℓ, ← Fintype.card_fun]
  exact Fintype.card_le_of_injective rep hrep

/-- The coverage bound supplies the average answering fraction required by the good-seed
estimate, for any oracle satisfying the decomposition contract. -/
theorem answeringResidues_average {r n : ℕ} [NeZero r] [Fact s.Prime] {rep : E → Fin ℓ → Bool}
    (hrep : Function.Injective rep) (hs : 2 ^ ℓ ≤ s) (hm : 2 ≤ m)
    (hn : Fintype.card E = n) (hL : L₀ n m ≤ n)
    (O : DecompOracle rep m s (threshold n m s)) (P : E) :
    2 / 5 * (r : ℝ) * Fintype.card (Seed m s) ≤
      ∑ σ : Seed m s, ((answeringResidues (r := r) P (O.dec σ)).card : ℝ) := by
  classical
  have hn0 : 0 < n := hn ▸ Fintype.card_pos
  have hn2 : n ≤ 2 ^ ℓ := hn ▸ card_le_bitWords hrep
  have hL' := (L_bounds (m := m) hn0 (hn2.trans hs)).1
  have hLbits : max ((Fintype.card E : ℝ) ^ (1 / m : ℝ)) (10 * m) ≤
      Fintype.card E * threshold n m s / s := by
    simpa only [hn, L₀, L] using hL'
  have hcount (a : ZMod r) :
      (2 / 5 : ℝ) * Fintype.card (Seed m s) ≤
        (#{σ : Seed m s | a ∈ answeringResidues P (O.dec σ)} : ℝ) := by
    have hc := coverage rep hrep hs (threshold_le hL) hm hLbits (a.val • P)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    have he : (univ.filter fun σ : Seed m s ↦ (decompSet rep σ (threshold n m s)
        (a.val • P)).Nonempty) = univ.filter fun σ ↦ a ∈ answeringResidues P (O.dec σ) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, answeringResidues, Option.isSome_iff_ne_none]
      exact Set.nonempty_iff_ne_empty.trans (not_congr (O.dec_eq_none_iff σ (a.val • P))).symm
    rwa [he] at hc
  have hswap :
      (∑ σ : Seed m s, ((answeringResidues (r := r) P (O.dec σ)).card : ℝ)) =
        ∑ a : ZMod r, (#{σ : Seed m s | a ∈ answeringResidues P (O.dec σ)} : ℝ) := by
    calc
      _ = ∑ σ : Seed m s, (#{a : ZMod r | a ∈ answeringResidues P (O.dec σ)} : ℝ) := by
        simp only [filter_mem_eq_inter, univ_inter]
      _ = _ := by
        simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact sum_comm
  rw [hswap]
  calc
    _ = ∑ _a : ZMod r, (2 / 5 : ℝ) * Fintype.card (Seed m s) := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun a _ ↦ hcount a

/-- At least three twentieths of seeds meet both cutoffs in a non-small group. -/
theorem le_card_goodSeeds_of_parameters {r n : ℕ} [NeZero r] [Fact s.Prime]
    {rep : E → Fin ℓ → Bool} (hrep : Function.Injective rep) (hs : 2 ^ ℓ ≤ s) (hm : 2 ≤ m)
    (hn : Fintype.card E = n) (hL : L₀ n m ≤ n)
    (O : DecompOracle rep m s (threshold n m s)) (P : E) :
    (3 / 20 : ℝ) * Fintype.card (Seed m s) ≤ (goodSeeds (r := r) O P).card := by
  have hn0 : 0 < n := hn ▸ Fintype.card_pos
  have hns : n ≤ s := hn ▸ (card_le_bitWords hrep).trans hs
  have hmin : 10 * (m : ℝ) ≤ L n m s := (le_max_right _ _).trans (L_bounds hn0 hns).1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) * L n m s := mul_pos (by linarith) (by linarith)
  exact le_card_goodSeeds O P hn (threshold_le hL) hpos
    (answeringResidues_average hrep hs hm hn hL O P)

end ECDLog.Master

/-! ## Success of a trial -/

namespace ECDLog.Master

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G] {ℓ m h r n : ℕ}

/-- A trial with a valid decomposition oracle succeeds on at least a
`Nat.totient r / (10 * r)` fraction of its coins. -/
theorem trial_success [NeZero r] [Fact h.Prime] {rep : G → Fin ℓ → Bool}
    (hrep : Function.Injective rep) (hh : 2 ^ ℓ ≤ h) (hm : 2 ≤ m) (hn : Fintype.card G = n)
    (hL : L₀ n m ≤ n) {P Q : G} {ξ : ZMod r}
    (hP : addOrderOf P = r) (hQ : Q = ξ.val • P)
    (O : DecompOracle rep m h (threshold n m h)) :
    (Nat.totient r : ℝ) / (10 * r) * Nat.card (Coins m h r (budget n m h)) ≤
      Nat.card {ω : Coins m h r (budget n m h) //
        (trial P Q (relationCount n m h) (List.ofFn ω.2)).run (O.dec ω.1) = some ξ} := by
  classical
  let B := budget n m h
  let k := relationCount n m h
  let W := Fin B → ZMod r
  let p : ℝ := (Nat.totient r : ℝ) / r
  let attempts (t v : W) : List (ZMod r × ZMod r) :=
    List.ofFn fun j ↦ (t j - v j * ξ, v j)
  let pass (σ : Seed m h) (t v : W) :=
    (trial P Q k (attempts t v)).run (O.dec σ) = some ξ
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hns : n ≤ h := by
    apply le_trans _ hh
    rw [← hn, ← Fintype.card_bool, ← Fintype.card_fin ℓ, ← Fintype.card_fun]
    exact Fintype.card_le_of_injective rep hrep
  have hL' := (L_bounds (m := m) (hn ▸ Fintype.card_pos) hns).1
  have hseed := le_card_goodSeeds_of_parameters (r := r) hrep hh hm hn hL O P
  let good := goodSeeds (r := r) O P
  have hseedSlice (σ : Seed m h) (hσ : σ ∈ good) :
      3 / 4 * (Fintype.card W : ℝ) * (p * Fintype.card W) ≤
        (#{tv : W × W | pass σ tv.1 tv.2} : ℝ) := by
    let reaches (t : W) := ((collectRel P Q k (attempts t 0)).run (O.dec σ)).isSome
    let A := (univ : Finset W).filter fun t ↦ reaches t
    let F := (univ : Finset W).filter fun t ↦ ¬ reaches t
    have hquota := card_trial_collect_failure_le hP hQ O hσ (by omega) hL' (0 : W)
    have he : F = univ.filter fun t : W ↦
        (collectRel P Q k (List.ofFn fun j ↦ (t j, (0 : W) j))).run (O.dec σ) = none := by
      ext t
      have hzero (j : Fin B) : (0 : W) j = 0 := rfl
      simp [F, reaches, attempts, hzero]
    have hF : 4 * (F.card : ℝ) ≤ Fintype.card W := by
      rw [he]
      simpa [W, B, k, Fintype.card_fun, ZMod.card] using hquota
    have hAF : (A.card : ℝ) + F.card = Fintype.card W := by
      exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset W)) fun t ↦ reaches t
    have hA : 3 / 4 * (Fintype.card W : ℝ) ≤ A.card := by linarith
    have hsize : (factorBaseSize rep σ (threshold n m h) : ℝ) ≤ 10 * m * L n m h := by
      have hs := (mem_filter.1 hσ).2.2
      linarith only [hs]
    have hslice (t : W) (ht : t ∈ A) :
        p * (Fintype.card W : ℝ) ≤ (#{v : W | pass σ t v} : ℝ) := by
      obtain ⟨rels, hrels⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ht).2
      have hselEq := collectRel_fixedTargets hP hQ (O.dec σ) k t (0 : W)
      change (collectRel P Q k (attempts t 0)).run (O.dec σ) = some rels at hrels
      change (collectRel P Q k (attempts t 0)).run (O.dec σ) = _ at hselEq
      let selected := selectRows (O.dec σ) k (List.ofFn fun i ↦ (i, (t i).val • P))
      have hmap : selected.map (attachCoefficients (fun i ↦ t i - (0 : W) i * ξ) 0) =
          some rels := hselEq.symm.trans hrels
      cases hs : selected with
      | none => simp [hs] at hmap
      | some rows =>
        have heq : attachCoefficients (fun i ↦ t i - (0 : W) i * ξ) 0 rows = rels := by
          simpa [hs] using hmap
        have hcols := columns_lt_of_good_size O σ P Q hsize hrels
        rw [← heq] at hcols
        rw [columns_fixedRows rows _ _ (0 : W) 0] at hcols
        have hcols' : (columns (attachCoefficients (0 : W) 0 rows)).card < rows.length := by
          simpa only [attachCoefficients, List.length_map] using hcols
        have hc := card_trial_success_fixedTargets hP hQ (O.dec σ)
          (fun R A ha ↦ (O.sound σ R A ha).2) k t hs hcols'
        change r * Nat.card {v : W // pass σ t v} = Nat.totient r * Nat.card W at hc
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at hc
        have hc' := congrArg (fun x : ℕ ↦ (x : ℝ)) hc
        push_cast at hc'
        dsimp [p]
        rw [div_mul_eq_mul_div, div_le_iff₀ hr]
        linarith
    rw [card_filter_prod]
    push_cast
    calc
      _ ≤ (A.card : ℝ) * (p * Fintype.card W) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      _ = ∑ _t ∈ A, p * (Fintype.card W : ℝ) := by simp
      _ ≤ ∑ t ∈ A, (#{v : W | pass σ t v} : ℝ) := sum_le_sum hslice
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
  let e : W × W ≃ (Fin B → ZMod r × ZMod r) :=
    { toFun := fun tv j ↦ (tv.1 j - tv.2 j * ξ, tv.2 j)
      invFun := fun uv ↦ (fun j ↦ (uv j).1 + (uv j).2 * ξ, fun j ↦ (uv j).2)
      left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ sub_add_cancel _ _) rfl
      right_inv := fun _ ↦ funext fun _ ↦ Prod.ext (add_sub_cancel_right _ _) rfl }
  let e' : Seed m h × (W × W) ≃ Coins m h r B := Equiv.prodCongr (Equiv.refl _) e
  let C : Finset (Seed m h × (W × W)) := univ.filter fun x ↦ pass x.1 x.2.1 x.2.2
  have hC : C.card = Nat.card {ω : Coins m h r B //
      (trial P Q k (List.ofFn ω.2)).run (O.dec ω.1) = some ξ} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply card_equiv e'
    simp [C, e', e, pass, attempts]
  have hCoins : Nat.card (Coins m h r B) =
      Fintype.card (Seed m h) * (Fintype.card W * Fintype.card W) := by
    rw [← Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
  let lower : ℝ := 3 / 4 * Fintype.card W * (p * Fintype.card W)
  have hC' : (3 / 20 : ℝ) * Fintype.card (Seed m h) * lower ≤ C.card := by
    dsimp only [C]
    rw [card_filter_prod]
    push_cast
    calc
      _ ≤ (good.card : ℝ) * lower :=
        mul_le_mul_of_nonneg_right hseed (by dsimp [lower]; positivity)
      _ = ∑ _σ ∈ good, lower := by simp
      _ ≤ ∑ σ ∈ good, (#{tv : W × W | pass σ tv.1 tv.2} : ℝ) := sum_le_sum hseedSlice
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
  change (Nat.totient r : ℝ) / (10 * r) * Nat.card (Coins m h r B) ≤ _
  rw [hCoins, ← hC]
  push_cast
  calc
    _ = (1 / 10 : ℝ) * (Fintype.card (Seed m h) * (p * Fintype.card W ^ 2)) := by
      dsimp [p]
      field_simp
    _ ≤ (3 / 20 : ℝ) * Fintype.card (Seed m h) * lower := by
      dsimp only [lower]
      nlinarith [show (0 : ℝ) ≤ Fintype.card (Seed m h) * (p * Fintype.card W ^ 2) by positivity]
    _ ≤ _ := hC'

end ECDLog.Master

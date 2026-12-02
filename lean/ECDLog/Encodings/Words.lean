import ECDLog.BTN.Compose
import Mathlib.Data.Fintype.Option

/-!
# Encodings of simple word operations

Lemma 2 of the paper: on `d`-bit words, addition, comparison, the zero test, gated
equality and copying have parsimonious encodings with `O(d)` edges and constant degree.
The constants are uniform in `d` (and in the fan-out `f` for copying).

Words of an interface `Fin k × Fin d` are read with `ECDLog.wordVal`.

## Main results

* `ECDLog.Words.add_hasParsimoniousEncoding`, `lt_…`, `zero_…`, `gatedEq_…`, `copy_…`.
* `ECDLog.HasEncoding.section`: hardcoding interface words to public constants
  ("we can replace any word with a public constant").
-/

namespace ECDLog

/-- The value of the `j`-th `d`-bit word of an interface assignment. -/
def wordVal {V : Type*} {d : ℕ} (w : V × Fin d → Bool) (j : V) : ℕ :=
  ofBits fun i ↦ w (j, i)

namespace Words

/-- `a + b = z` for `d`-bit words `a`, `b` and a `(d+1)`-bit word `z`. -/
def addLang (d : ℕ) : Set (Fin d ⊕ Fin d ⊕ Fin (d + 1) → Bool) :=
  {w | ofBits (fun i ↦ w (.inl i)) + ofBits (fun i ↦ w (.inr (.inl i))) =
    ofBits (fun i ↦ w (.inr (.inr i)))}

/-- `a < b` for `d`-bit words. -/
def ltLang (d : ℕ) : Set (Fin 2 × Fin d → Bool) :=
  {w | wordVal w 0 < wordVal w 1}

/-- `a = 0` for a `d`-bit word. -/
def zeroLang (d : ℕ) : Set (Fin d → Bool) :=
  {w | ofBits w = 0}

/-- Gated equality `σ → a = b` for a selector bit `σ` and `d`-bit words. -/
def gatedEqLang (d : ℕ) : Set (Unit ⊕ Fin 2 × Fin d → Bool) :=
  {w | w (.inl ()) = true → ∀ i, w (.inr (0, i)) = w (.inr (1, i))}

/-- `f + 1` copies of a `d`-bit word. -/
def copyLang (d f : ℕ) : Set (Fin (f + 1) × Fin d → Bool) :=
  {w | ∀ k i, w (k, i) = w (0, i)}

/-! ### Ripple-carry chains -/

/-- The ripple-carry relations for `a + b + β = z`: `aᵢ + bᵢ + cᵢ = zᵢ + 2 cᵢ₊₁`, `c₀ = β`, and
the last carry is the top bit, `c_d = z_d`. -/
structure Ripple {d : ℕ} (a b : Fin d → Bool) (β : Bool) (z c : Fin (d + 1) → Bool) : Prop where
  first : c 0 = β
  step : ∀ i : Fin d, (a i).toNat + (b i).toNat + (c i.castSucc).toNat =
    (z i.castSucc).toNat + 2 * (c i.succ).toNat
  last : c (Fin.last d) = z (Fin.last d)

theorem Ripple.tail {d : ℕ} {a b : Fin (d + 1) → Bool} {β : Bool} {z c : Fin (d + 2) → Bool}
    (h : Ripple a b β z c) :
    Ripple (Fin.tail a) (Fin.tail b) (c 1) (Fin.tail z) (Fin.tail c) where
  first := rfl
  step j := by
    have := h.step j.succ
    simpa only [Fin.tail, Fin.succ_castSucc] using this
  last := by
    simpa only [Fin.tail, Fin.succ_last] using h.last

theorem Ripple.step_zero {d : ℕ} {a b : Fin (d + 1) → Bool} {β : Bool}
    {z c : Fin (d + 2) → Bool} (h : Ripple a b β z c) :
    (a 0).toNat + (b 0).toNat + β.toNat = (z 0).toNat + 2 * (c 1).toNat := by
  have := h.step 0
  rwa [Fin.castSucc_zero, h.first, Fin.succ_zero_eq_one] at this

/-- Ripple-carry chains add correctly. -/
theorem Ripple.sound {d : ℕ} {a b : Fin d → Bool} {β : Bool} {z c : Fin (d + 1) → Bool}
    (h : Ripple a b β z c) : ofBits a + ofBits b + β.toNat = ofBits z := by
  induction d generalizing β with
  | zero =>
    have : z 0 = β := h.last.symm.trans h.first
    simp [ofBits_succ, this]
  | succ d ih =>
    have h0 := h.step_zero
    have := ih h.tail
    rw [ofBits_succ a, ofBits_succ b, ofBits_succ z]
    omega

theorem eq_of_toNat_eq {u v : Bool} (h : u.toNat = v.toNat) : u = v := by
  cases u <;> cases v <;> simp_all

/-- Every correct sum has a ripple-carry chain. -/
theorem Ripple.exists_of_add {d : ℕ} {a b : Fin d → Bool} {β : Bool} {z : Fin (d + 1) → Bool}
    (h : ofBits a + ofBits b + β.toNat = ofBits z) : ∃ c, Ripple a b β z c := by
  induction d generalizing β with
  | zero =>
    refine ⟨fun _ ↦ β, ⟨rfl, fun i ↦ i.elim0, ?_⟩⟩
    rw [ofBits_succ z] at h
    simp only [ofBits_zero, zero_add, mul_zero, add_zero] at h
    exact (eq_of_toNat_eq h).trans (congrArg z (Fin.ext rfl : (0 : Fin 1) = Fin.last 0))
  | succ d ih =>
    rw [ofBits_succ a, ofBits_succ b, ofBits_succ z] at h
    have ha := Bool.toNat_le (a 0)
    have hb := Bool.toNat_le (b 0)
    have hβ := Bool.toNat_le β
    have hz0 := Bool.toNat_le (z 0)
    -- The first carry.
    set c₁ : Bool := decide (2 ≤ (a 0).toNat + (b 0).toNat + β.toNat) with hc₁def
    have hc₁ : (a 0).toNat + (b 0).toNat + β.toNat = (z 0).toNat + 2 * c₁.toNat := by
      by_cases h2 : 2 ≤ (a 0).toNat + (b 0).toNat + β.toNat
      · simp only [hc₁def, h2, decide_true, Bool.toNat_true]
        omega
      · simp only [hc₁def, h2, decide_false, Bool.toNat_false]
        omega
    obtain ⟨c', hc'⟩ := ih (β := c₁) (a := Fin.tail a) (b := Fin.tail b) (z := Fin.tail z)
      (by omega)
    refine ⟨Fin.cons β c', ⟨rfl, fun i ↦ ?_, ?_⟩⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one]
        rw [show (Fin.cons β c' : Fin (d + 2) → Bool) 1 = c' 0 from rfl, hc'.first]
        exact hc₁
      · have := hc'.step j
        simpa only [← Fin.succ_castSucc, Fin.cons_succ, Fin.tail] using this
    · rw [← Fin.succ_last, Fin.cons_succ, hc'.last]
      rfl

/-- Ripple-carry chains are unique. -/
theorem Ripple.unique {d : ℕ} {a b : Fin d → Bool} {β : Bool} {z c c' : Fin (d + 1) → Bool}
    (h : Ripple a b β z c) (h' : Ripple a b β z c') : c = c' := by
  induction d generalizing β with
  | zero =>
    funext i
    rw [Fin.fin_one_eq_zero i, h.first, h'.first]
  | succ d ih =>
    have h₀ := h.step_zero
    have h₀' := h'.step_zero
    have h1 : c 1 = c' 1 := eq_of_toNat_eq (by omega)
    have := ih (h1 ▸ h.tail) h'.tail
    rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail c', this, h.first, h'.first]

/-! ### The gadgets -/

/-- `a + b + β = z` for `d`-bit words `a`, `b`, a carry-in bit `β`, and a `(d+1)`-bit `z`. -/
def addCLang (d : ℕ) (β : Bool) : Set (Fin d ⊕ Fin d ⊕ Fin (d + 1) → Bool) :=
  {w | ofBits (fun i ↦ w (.inl i)) + ofBits (fun i ↦ w (.inr (.inl i))) + β.toNat =
    ofBits (fun i ↦ w (.inr (.inr i)))}

/-- The scopes of the ripple-carry adder on interface bits and carries: one vertex per
position, and one checking `c₀ = β` and `c_d = z_d`. -/
def adderScopes (d : ℕ) :
    Option (Fin d) → Fin 5 → (Fin d ⊕ Fin d ⊕ Fin (d + 1)) ⊕ Fin (d + 1)
  | none => ![.inr 0, .inr (Fin.last d), .inl (.inr (.inr (Fin.last d))), .inr 0, .inr 0]
  | some i => ![.inl (.inl i), .inl (.inr (.inl i)), .inr i.castSucc,
      .inl (.inr (.inr i.castSucc)), .inr i.succ]

/-- The checks of the ripple-carry adder. -/
def adderChecks {d : ℕ} (β : Bool) : Option (Fin d) → (Fin 5 → Bool) → Prop
  | none => fun u ↦ u 0 = β ∧ u 1 = u 2
  | some _ => fun u ↦ (u 0).toNat + (u 1).toNat + (u 2).toNat = (u 3).toNat + 2 * (u 4).toNat

theorem sat_adder_iff {d : ℕ} {β : Bool}
    {x : (Fin d ⊕ Fin d ⊕ Fin (d + 1)) ⊕ Fin (d + 1) → Bool} :
    (CNet.ofScopes 5 (adderScopes d) (adderChecks β)).Sat x ↔
      Ripple (fun i ↦ x (.inl (.inl i))) (fun i ↦ x (.inl (.inr (.inl i)))) β
        (fun i ↦ x (.inl (.inr (.inr i)))) (fun i ↦ x (.inr i)) := by
  rw [CNet.sat_ofScopes]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h none
    exact ⟨by simpa [adderScopes] using h₁,
      fun i ↦ by simpa [adderScopes, adderChecks] using h (some i),
      by simpa [adderScopes] using h₂⟩
  · rintro h (_ | i)
    · exact ⟨by simpa [adderScopes] using h.first, by simpa [adderScopes] using h.last⟩
    · simpa [adderScopes, adderChecks] using h.step i

/-- Addition with carry-in has a parsimonious encoding with `14 (d + 1)` edges and degree `5`. -/
theorem addC_hasParsimoniousEncoding (d : ℕ) (β : Bool) :
    HasParsimoniousEncoding (addCLang d β) (14 * (d + 1)) 5 := by
  have h := CNet.hasParsimoniousEncoding_ofScopes (adderScopes d) (adderChecks β)
    (ι := Function.Embedding.inl) (L := addCLang d β) (fun w ↦ ?_) ?_
  · refine h.mono ?_ (by norm_num)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    push_cast
    linarith
  · constructor
    · intro hw
      obtain ⟨c, hc⟩ := Ripple.exists_of_add hw
      exact ⟨Sum.elim w c, sat_adder_iff.2 hc, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (sat_adder_iff.1 hx).sound
  · intro x hx x' hx' hxx'
    have hw : ∀ e, x (.inl e) = x' (.inl e) := congrFun hxx'
    have h₁ := sat_adder_iff.1 hx
    have h₂ := sat_adder_iff.1 hx'
    simp only [hw] at h₁
    have hc := h₁.unique h₂
    funext e
    rcases e with e | i
    · exact hw e
    · exact congrFun hc i

theorem add_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ d : ℕ, HasParsimoniousEncoding (addLang d) (C * (d + 1)) C := by
  refine ⟨14, fun d ↦ ?_⟩
  have := addC_hasParsimoniousEncoding d false
  simp only [addCLang, Bool.toNat_false, add_zero] at this
  exact this.mono le_rfl (by norm_num)

/-- The scopes of the comparator: `x + t + 1 = y` for a guessed word `t`, with interface
`(x, y)`. -/
def ltScopes (d : ℕ) : Option (Fin d) → Fin 5 → (Fin 2 × Fin d) ⊕ (Fin d ⊕ Fin (d + 1))
  | none => ![.inr (.inr 0), .inr (.inr (Fin.last d)), .inr (.inr 0), .inr (.inr 0),
      .inr (.inr 0)]
  | some i => ![.inl (0, i), .inr (.inl i), .inr (.inr i.castSucc), .inl (1, i),
      .inr (.inr i.succ)]

/-- The checks of the comparator. -/
def ltChecks {d : ℕ} : Option (Fin d) → (Fin 5 → Bool) → Prop
  | none => fun u ↦ u 0 = true ∧ u 1 = false
  | some _ => fun u ↦ (u 0).toNat + (u 1).toNat + (u 2).toNat = (u 3).toNat + 2 * (u 4).toNat

/-- `y` padded by a zero top bit. -/
def padTop {d : ℕ} (y : Fin d → Bool) : Fin (d + 1) → Bool :=
  Fin.lastCases false fun i ↦ y i

theorem ofBits_padTop {d : ℕ} (y : Fin d → Bool) : ofBits (padTop y) = ofBits y := by
  have : Fin.init (padTop y) = y := funext fun i ↦ by simp [Fin.init, padTop]
  rw [ofBits_castSucc, this]
  simp [padTop]

theorem sat_lt_iff {d : ℕ} {x : (Fin 2 × Fin d) ⊕ (Fin d ⊕ Fin (d + 1)) → Bool} :
    (CNet.ofScopes 5 (ltScopes d) ltChecks).Sat x ↔
      Ripple (fun i ↦ x (.inl (0, i))) (fun i ↦ x (.inr (.inl i))) true
        (padTop fun i ↦ x (.inl (1, i))) (fun i ↦ x (.inr (.inr i))) := by
  rw [CNet.sat_ofScopes]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h none
    exact ⟨by simpa [ltScopes] using h₁,
      fun i ↦ by simpa [ltScopes, ltChecks, padTop] using h (some i),
      by simpa [ltScopes, padTop] using h₂⟩
  · rintro h (_ | i)
    · exact ⟨by simpa [ltScopes] using h.first, by simpa [ltScopes, padTop] using h.last⟩
    · simpa [ltScopes, ltChecks, padTop] using h.step i

theorem lt_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ d : ℕ, HasParsimoniousEncoding (ltLang d) (C * (d + 1)) C := by
  refine ⟨14, fun d ↦ ?_⟩
  have h := CNet.hasParsimoniousEncoding_ofScopes (ltScopes d) ltChecks
    (ι := Function.Embedding.inl) (L := ltLang d) (fun w ↦ ?_) ?_
  · refine h.mono ?_ (by norm_num)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    push_cast
    nlinarith
  · constructor
    · intro hw
      simp only [ltLang, wordVal, Set.mem_ofPred_eq] at hw
      -- Guess `t = y - x - 1`.
      have hy := ofBits_lt_two_pow fun i ↦ w (1, i)
      obtain ⟨c, hc⟩ := Ripple.exists_of_add (a := fun i ↦ w (0, i))
        (b := toBits d (ofBits (fun i ↦ w (1, i)) - ofBits (fun i ↦ w (0, i)) - 1))
        (β := true) (z := padTop fun i ↦ w (1, i)) (by
          rw [ofBits_toBits (by omega), ofBits_padTop, Bool.toNat_true]
          omega)
      exact ⟨Sum.elim w (Sum.elim _ c), sat_lt_iff.2 hc, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have := (sat_lt_iff.1 hx).sound
      rw [ofBits_padTop, Bool.toNat_true] at this
      simp only [ltLang, wordVal, Set.mem_ofPred_eq, Function.comp_apply,
        Function.Embedding.inl_apply]
      omega
  · intro x hx x' hx' hxx'
    have hw : ∀ e, x (.inl e) = x' (.inl e) := congrFun hxx'
    have h₁ := sat_lt_iff.1 hx
    have h₂ := sat_lt_iff.1 hx'
    simp only [hw] at h₁
    -- The guessed word is determined by `x + t + 1 = y`, and then so are the carries.
    have ht : (fun i ↦ x (.inr (.inl i))) = fun i ↦ x' (.inr (.inl i)) := by
      have e₁ := h₁.sound
      have e₂ := h₂.sound
      exact ofBits_injective (by omega)
    rw [ht] at h₁
    have hc := h₁.unique h₂
    funext e
    rcases e with e | i | i
    · exact hw e
    · exact congrFun ht i
    · exact congrFun hc i

theorem ofBits_eq_zero_iff {d : ℕ} {w : Fin d → Bool} : ofBits w = 0 ↔ ∀ i, w i = false := by
  constructor
  · intro h i
    have := congrFun (toBits_ofBits w) i
    rw [h] at this
    simpa [toBits] using this.symm
  · intro h
    simp [ofBits, h]

theorem zero_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ d : ℕ, HasParsimoniousEncoding (zeroLang d) (C * (d + 1)) C := by
  refine ⟨3, fun d ↦ ?_⟩
  have h := CNet.hasParsimoniousEncoding_ofScopes (t := 1) (fun i : Fin d ↦ ![i])
    (fun _ u ↦ u 0 = false) (ι := Function.Embedding.refl _) (L := zeroLang d)
    (fun w ↦ ?_) (fun x _ x' _ h ↦ h)
  · refine h.mono ?_ (by norm_num)
    simp only [Fintype.card_fin]
    push_cast
    linarith
  · simp only [zeroLang, Set.mem_ofPred_eq, ofBits_eq_zero_iff, CNet.sat_ofScopes,
      Function.Embedding.coe_refl, Function.comp_id]
    exact ⟨fun hw ↦ ⟨w, fun i ↦ by simpa using hw i, rfl⟩, fun ⟨x, hx, hxw⟩ i ↦ by
      subst hxw; simpa using hx i⟩

theorem gatedEq_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ d : ℕ, HasParsimoniousEncoding (gatedEqLang d) (C * (d + 1)) C := by
  refine ⟨9, fun d ↦ ?_⟩
  have h := CNet.hasParsimoniousEncoding_ofScopes (t := 3)
    (fun i : Fin d ↦ ![.inl (), .inr (0, i), .inr (1, i)])
    (fun _ u ↦ u 0 = true → u 1 = u 2) (ι := Function.Embedding.refl _) (L := gatedEqLang d)
    (fun w ↦ ?_) (fun x _ x' _ h ↦ h)
  · refine h.mono ?_ (by norm_num)
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  · simp only [gatedEqLang, Set.mem_ofPred_eq, CNet.sat_ofScopes,
      Function.Embedding.coe_refl, Function.comp_id]
    exact ⟨fun hw ↦ ⟨w, fun i hσ ↦ by simpa using hw (by simpa using hσ) i, rfl⟩,
      fun ⟨x, hx, hxw⟩ hσ i ↦ by subst hxw; simpa using hx i (by simpa using hσ)⟩

theorem copy_hasParsimoniousEncoding :
    ∃ C : ℝ, ∀ d f : ℕ, HasParsimoniousEncoding (copyLang d f) (C * (f + 1) * (d + 1)) C := by
  refine ⟨5, fun d f ↦ ?_⟩
  have h := CNet.hasParsimoniousEncoding_ofScopes (t := 2)
    (fun p : Fin (f + 1) × Fin d ↦ ![p, (0, p.2)])
    (fun _ u ↦ u 0 = u 1) (ι := Function.Embedding.refl _) (L := copyLang d f)
    (fun w ↦ ?_) (fun x _ x' _ h ↦ h)
  · refine h.mono ?_ (by norm_num)
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  · simp only [copyLang, Set.mem_ofPred_eq, CNet.sat_ofScopes,
      Function.Embedding.coe_refl, Function.comp_id]
    exact ⟨fun hw ↦ ⟨w, fun p ↦ by simpa using hw p.1 p.2, rfl⟩,
      fun ⟨x, hx, hxw⟩ k i ↦ by subst hxw; simpa using hx (k, i)⟩

end Words

/-- The *section* of `L ⊆ {0,1}^{I ⊕ I'}` at the constant `c : I' → Bool`: the words `w` with
`(w, c) ∈ L`. -/
def langSection {I I' : Type} (L : Set (I ⊕ I' → Bool)) (c : I' → Bool) : Set (I → Bool) :=
  {w | Sum.elim w c ∈ L}

/-! ### Pinning edges to constants -/

namespace BTN

variable {I I' : Type} (N : BTN) (κ : I' ↪ N.E) (c : I' → Bool)

/-- The pinned edges that have no endpoint in `N`. -/
def Unattached : Type :=
  {k : I' // ∀ v, κ k ∉ N.inc v}

instance [Finite I'] : Finite (N.Unattached κ) :=
  Subtype.finite

/-- Pinning the edges `κ k` to the constants `c k`: every endpoint of a pinned edge also checks
its value, and a pinned edge without endpoint gets a new degree-one vertex checking it. -/
@[reducible]
noncomputable def pin : BTN where
  V := N.V ⊕ N.Unattached κ
  E := N.E
  instFintypeV := by
    haveI : Finite I' := Finite.of_injective κ κ.injective
    letI : Fintype (N.Unattached κ) := Fintype.ofFinite _
    exact inferInstanceAs (Fintype (N.V ⊕ N.Unattached κ))
  inc := Sum.elim N.inc fun k ↦ {κ k.1}
  pred := Sum.elim (fun v x ↦ N.pred v x ∧ ∀ k, κ k ∈ N.inc v → x (κ k) = c k)
    fun k x ↦ x (κ k.1) = c k.1
  pred_congr := by
    rintro (v | k) x y h hx
    · exact ⟨N.pred_congr v x y h hx.1, fun k hk ↦ (h _ hk).symm.trans (hx.2 k hk)⟩
    · exact (h _ (Finset.mem_singleton_self _)).symm.trans hx
  card_le_two := by
    intro e s hs
    by_cases hk : ∃ k : N.Unattached κ, Sum.inr k ∈ s
    · -- A new vertex is the only endpoint of its edge.
      obtain ⟨k, hk⟩ := hk
      have hek : e = κ k.1 := by simpa using hs _ hk
      have : s ⊆ {Sum.inr k} := by
        rintro (v | k') hv
        · exact absurd (hek ▸ hs _ hv) (k.2 v)
        · have : e = κ k'.1 := by simpa using hs _ hv
          have : k' = k := Subtype.ext (κ.injective (this.symm.trans hek))
          simp [this]
      exact (Finset.card_le_card this).trans (by simp)
    · let t := s.preimage Sum.inl Sum.inl_injective.injOn
      have : s ⊆ t.map Function.Embedding.inl := by
        rintro (v | k) hv
        · simpa [t] using hv
        · exact absurd ⟨k, hv⟩ hk
      exact (Finset.card_le_card this).trans <| (Finset.card_map _).trans_le <|
        N.card_le_two e t fun v hv ↦ hs _ (Finset.mem_preimage.1 hv)

variable {N κ c}

theorem sat_pin_iff {x : N.E → Bool} : (N.pin κ c).Sat x ↔ N.Sat x ∧ ∀ k, x (κ k) = c k := by
  constructor
  · intro h
    refine ⟨fun v ↦ (h (.inl v)).1, fun k ↦ ?_⟩
    by_cases hk : ∃ v, κ k ∈ N.inc v
    · obtain ⟨v, hv⟩ := hk
      exact (h (.inl v)).2 k hv
    · exact h (.inr ⟨k, fun v hv ↦ hk ⟨v, hv⟩⟩)
  · rintro ⟨h₁, h₂⟩ (v | k)
    · exact ⟨h₁ v, fun k _ ↦ h₂ k⟩
    · exact h₂ k.1

variable (N κ c) in
theorem degree_pin :
    (N.pin κ c).degree ≤ max N.degree 1 := by
  rw [degree_le_iff]
  rintro (v | k)
  · exact (N.card_inc_le_degree v).trans (le_max_left _ _)
  · simp [pin]

variable {L : Set (I ⊕ I' → Bool)} {ι : I ⊕ I' ↪ N.E}

theorem Encodes.pin (h : N.Encodes ι L) (c : I' → Bool) :
    (N.pin (Function.Embedding.inr.trans ι) c).Encodes (Function.Embedding.inl.trans ι)
      (langSection L c) := by
  refine ⟨fun w ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · obtain ⟨x, hx, hxw⟩ := (h.mem_iff _).1 hw
    exact ⟨x, sat_pin_iff.2 ⟨hx, fun k ↦ congrFun hxw (.inr k)⟩,
      funext fun i ↦ congrFun hxw (.inl i)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hc⟩ := sat_pin_iff.1 hx
    refine (h.mem_iff _).2 ⟨x, hx, funext ?_⟩
    rintro (i | k)
    · rfl
    · exact hc k

theorem EncodesParsimoniously.pin (h : N.EncodesParsimoniously ι L) (c : I' → Bool) :
    (N.pin (Function.Embedding.inr.trans ι) c).EncodesParsimoniously
      (Function.Embedding.inl.trans ι) (langSection L c) := by
  refine ⟨h.toEncodes.pin c, fun x hx x' hx' hxx' ↦ ?_⟩
  obtain ⟨hx, hc⟩ := sat_pin_iff.1 hx
  obtain ⟨hx', hc'⟩ := sat_pin_iff.1 hx'
  refine h.injOn hx hx' (funext ?_)
  rintro (i | k)
  · exact congrFun hxx' i
  · exact (hc k).trans (hc' k).symm

end BTN

/-- Hardcoding some interface edges to public constants keeps the size and the degree bound
(up to degree `1`), and parsimony. -/
theorem HasParsimoniousEncoding.langSection {I I' : Type} {L : Set (I ⊕ I' → Bool)}
    {s δ : ℝ} (h : HasParsimoniousEncoding L s δ) (c : I' → Bool) :
    HasParsimoniousEncoding (langSection L c) s (max δ 1) := by
  obtain ⟨G, hs, hδ⟩ := h
  refine ⟨⟨⟨G.net.pin _ c, _, G.encodes.pin c⟩, G.parsimonious.pin c⟩, hs, ?_⟩
  have : ((G.net.pin (Function.Embedding.inr.trans G.ι) c).degree : ℝ) ≤
      max (G.net.degree : ℝ) 1 := by exact_mod_cast BTN.degree_pin _ _ c
  exact this.trans (max_le_max hδ le_rfl)

theorem HasEncoding.langSection {I I' : Type} {L : Set (I ⊕ I' → Bool)} {s δ : ℝ}
    (h : HasEncoding L s δ) (c : I' → Bool) : HasEncoding (langSection L c) s (max δ 1) := by
  obtain ⟨G, hs, hδ⟩ := h
  refine ⟨⟨G.net.pin _ c, _, G.encodes.pin c⟩, hs, ?_⟩
  have : ((G.net.pin (Function.Embedding.inr.trans G.ι) c).degree : ℝ) ≤
      max (G.net.degree : ℝ) 1 := by exact_mod_cast BTN.degree_pin _ _ c
  exact this.trans (max_le_max hδ le_rfl)

end ECDLog

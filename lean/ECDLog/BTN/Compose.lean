import ECDLog.BTN.Constraint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Composing gadgets

Paragraph "Composing gadgets" in Section 4.3 (Encoding for Modular Arithmetic) of the paper: gadgets
share words, and a satisfying assignment of the combined network is a choice of values for all words
that every gadget accepts.

`ECDLog.HasEncoding.compose`: given global bits `W`, an interface `ψ : J ↪ W`, and gadgets
`k : K` encoding `L k` whose interface position `i` is wired to the global bit `φ k i`, the
language `{w | ∃ x : W → Bool, x ∘ ψ = w ∧ ∀ k, x ∘ φ k ∈ L k}` has an encoding with at most
`|W| + 9 ∑_k s_k` edges and the common degree bound `δ ≥ 3`. It is parsimonious if the gadgets
are and the global bits are determined by the interface.

-/

namespace ECDLog

open Finset

/-! ### Encodings from constraint networks -/

namespace CNet

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (M : CNet V E) {ι : I ↪ E} {L : Set (I → Bool)}

/-- The interface of the BTN of a constraint network. -/
def ιB (ι : I ↪ E) : I ↪ M.Edge :=
  ι.trans ⟨Sum.inl, Sum.inl_injective⟩

theorem encodes_toBTN (h : M.Encodes ι L) : M.toBTN.Encodes (M.ιB ι) L := by
  refine ⟨fun w ↦ ⟨fun hw ↦ ?_, fun ⟨y, hy, hyw⟩ ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (h w).1 hw
    exact ⟨M.ext x, M.sat_ext_iff.2 hx, rfl⟩
  · exact (h w).2 ⟨y ∘ .inl, (M.sat_toBTN_iff.1 hy).1, hyw⟩

theorem injOn_toBTN (h : M.InjOnSat ι) :
    Set.InjOn (fun y : M.Edge → Bool ↦ y ∘ M.ιB ι) {y | M.toBTN.Sat y} := by
  intro y hy y' hy' hyy'
  have h₁ := M.sat_toBTN_iff.1 hy
  have h₂ := M.sat_toBTN_iff.1 hy'
  have := h h₁.1 h₂.1 hyy'
  rw [h₁.2, h₂.2]
  exact congrArg M.ext this

omit [DecidableEq V] [DecidableEq E] in
theorem hasEncoding (h : M.Encodes ι L) :
    HasEncoding L (Fintype.card E + 2 * M.totalInc) (max M.maxInc 3) := by
  classical
  refine ⟨⟨M.toBTN, M.ιB ι, M.encodes_toBTN h⟩, ?_, ?_⟩
  · rw [M.numEdges_toBTN, Nat.card_eq_fintype_card]
    push_cast
    rfl
  · exact_mod_cast M.degree_toBTN

omit [DecidableEq V] [DecidableEq E] in
theorem hasParsimoniousEncoding (h : M.Encodes ι L) (hinj : M.InjOnSat ι) :
    HasParsimoniousEncoding L (Fintype.card E + 2 * M.totalInc) (max M.maxInc 3) := by
  classical
  refine ⟨⟨⟨M.toBTN, M.ιB ι, M.encodes_toBTN h⟩,
    ⟨M.encodes_toBTN h, M.injOn_toBTN hinj⟩⟩, ?_, ?_⟩
  · rw [M.numEdges_toBTN, Nat.card_eq_fintype_card]
    push_cast
    rfl
  · exact_mod_cast M.degree_toBTN

/-! ### Constraint networks from scopes -/

/-- The constraint network whose vertex `v` reads the `t` bits `sc v` and checks `P v` on them. -/
def ofScopes {V' E' : Type*} [DecidableEq E'] (t : ℕ) (sc : V' → Fin t → E')
    (P : V' → (Fin t → Bool) → Prop) : CNet V' E' where
  inc v := univ.image (sc v)
  pred v x := P v (x ∘ sc v)
  pred_congr v x y h hx := by
    have : x ∘ sc v = y ∘ sc v := funext fun j ↦ h _ (mem_image_of_mem _ (mem_univ j))
    simpa only [← this] using hx

theorem sat_ofScopes {V' E' : Type*} [DecidableEq E'] {t : ℕ} {sc : V' → Fin t → E'}
    {P : V' → (Fin t → Bool) → Prop} {x : E' → Bool} :
    (ofScopes t sc P).Sat x ↔ ∀ v, P v (x ∘ sc v) :=
  Iff.rfl

omit [DecidableEq V] in
/-- A constraint network from scopes of size `t` on `|V|` vertices encodes with at most
`|E| + 2 t |V|` edges and degree `max t 3`. -/
theorem hasParsimoniousEncoding_ofScopes {t : ℕ} (sc : V → Fin t → E)
    (P : V → (Fin t → Bool) → Prop) (h : (ofScopes t sc P).Encodes ι L)
    (hinj : (ofScopes t sc P).InjOnSat ι) :
    HasParsimoniousEncoding L (Fintype.card E + 2 * t * Fintype.card V) (max t 3) := by
  classical
  refine ((ofScopes t sc P).hasParsimoniousEncoding h hinj).mono ?_ ?_
  · have : (ofScopes t sc P).totalInc ≤ t * Fintype.card V := by
      calc (ofScopes t sc P).totalInc ≤ ∑ _v : V, t :=
            sum_le_sum fun v _ ↦ card_image_le.trans (by simp)
        _ = t * Fintype.card V := by simp [mul_comm]
    have : ((ofScopes t sc P).totalInc : ℝ) ≤ t * Fintype.card V := by exact_mod_cast this
    linarith
  · have : (ofScopes t sc P).maxInc ≤ t :=
      (maxInc_le_iff _).2 fun v ↦ card_image_le.trans (by simp)
    have : max (ofScopes t sc P).maxInc 3 ≤ max t 3 := max_le_max this le_rfl
    exact_mod_cast this

end CNet

/-! ### Single-vertex gadgets -/

/-! ### Composition -/

/-- The language of a composition: interface values of global assignments that every gadget
accepts. -/
def composeLang {J W K : Type} (ψ : J ↪ W) {I : K → Type} (φ : ∀ k, I k → W)
    (L : ∀ k, Set (I k → Bool)) : Set (J → Bool) :=
  {w | ∃ x : W → Bool, x ∘ ψ = w ∧ ∀ k, x ∘ φ k ∈ L k}

theorem BTN.sum_card_inc_le (N : BTN) : ∑ v, (N.inc v).card ≤ 2 * Fintype.card N.E := by
  classical
  calc ∑ v, (N.inc v).card = ∑ v, ∑ e, if e ∈ N.inc v then 1 else 0 := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [← card_filter]
        congr 1
        ext e
        simp
    _ = ∑ e, ∑ v, if e ∈ N.inc v then 1 else 0 := sum_comm
    _ = ∑ e, (univ.filter fun v ↦ e ∈ N.inc v).card := by simp only [card_filter]
    _ ≤ ∑ _e : N.E, 2 := sum_le_sum fun e _ ↦
        N.card_le_two e _ fun v hv ↦ (mem_filter.1 hv).2
    _ = 2 * Fintype.card N.E := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

section Compose

variable {J W K : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
  (ψ : J ↪ W) {I : K → Type} [∀ k, Fintype (I k)] (φ : ∀ k, I k → W)
  {L : ∀ k, Set (I k → Bool)} (G : ∀ k, Encoding (I k) (L k))

variable (W) in
/-- The edges of a composition: the global bits and the edges of all gadgets. -/
abbrev ComposeEdge : Type :=
  W ⊕ Σ k, (G k).E

/-- The constraint network of a composition: the vertices of all gadgets, and one wire per
interface position of each gadget, tying it to its global bit. -/
noncomputable def composeNet :
    CNet ((Σ k, (G k).V) ⊕ (Σ k, I k)) (ComposeEdge W G) where
  inc := Sum.elim (fun kv ↦ ((G kv.1).net.inc kv.2).map
      ⟨fun e ↦ .inr ⟨kv.1, e⟩, fun _ _ h ↦ by simpa using h⟩)
    fun ki ↦ {.inr ⟨ki.1, (G ki.1).ι ki.2⟩, .inl (φ ki.1 ki.2)}
  pred := Sum.elim (fun kv x ↦ (G kv.1).net.pred kv.2 fun e ↦ x (.inr ⟨kv.1, e⟩))
    fun ki x ↦ x (.inr ⟨ki.1, (G ki.1).ι ki.2⟩) = x (.inl (φ ki.1 ki.2))
  pred_congr := by
    rintro (⟨k, v⟩ | ⟨k, i⟩) x y hxy hx
    · refine (G k).net.pred_congr v _ _ (fun e he ↦ ?_) hx
      exact hxy _ (mem_map_of_mem _ he)
    · simp only [Sum.elim_inr] at hx ⊢
      rw [← hxy _ (by simp), ← hxy _ (by simp), hx]

/-- The values of the edges of gadget `k`. -/
def section_ (x : ComposeEdge W G → Bool) (k : K) : (G k).E → Bool :=
  fun e ↦ x (.inr ⟨k, e⟩)

omit [Fintype W] [Fintype K] [∀ k, Fintype (I k)] in
theorem sat_composeNet_iff {x : ComposeEdge W G → Bool} :
    (composeNet φ G).Sat x ↔ ∀ k, (G k).net.Sat (section_ G x k) ∧
      section_ G x k ∘ (G k).ι = (x ∘ .inl) ∘ φ k := by
  constructor
  · intro h k
    refine ⟨fun v ↦ h (.inl ⟨k, v⟩), funext fun i ↦ h (.inr ⟨k, i⟩)⟩
  · rintro h (⟨k, v⟩ | ⟨k, i⟩)
    · exact (h k).1 v
    · exact congrFun (h k).2 i

omit [Fintype W] [Fintype K] [∀ k, Fintype (I k)] in
theorem composeNet_encodes :
    (composeNet φ G).Encodes (ψ.trans ⟨Sum.inl, Sum.inl_injective⟩) (composeLang ψ φ L) := by
  classical
  intro w
  constructor
  · rintro ⟨xW, rfl, hxW⟩
    choose xs hxs using fun k ↦ (G k).encodes.exists_sat (hxW k)
    refine ⟨Sum.elim xW fun ke ↦ xs ke.1 ke.2, sat_composeNet_iff φ G |>.2 fun k ↦
      ⟨(hxs k).1, (hxs k).2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inl, rfl, fun k ↦ ?_⟩
    rw [← ((sat_composeNet_iff φ G).1 hx k).2]
    exact (G k).encodes.comp_mem ((sat_composeNet_iff φ G).1 hx k).1

omit [Fintype W] [Fintype K] [∀ k, Fintype (I k)] in
theorem composeNet_injOnSat (hG : ∀ k, (G k).net.EncodesParsimoniously (G k).ι (L k))
    (hdet : ∀ x x' : W → Bool, (∀ k, x ∘ φ k ∈ L k) → (∀ k, x' ∘ φ k ∈ L k) →
      x ∘ ψ = x' ∘ ψ → x = x') :
    (composeNet φ G).InjOnSat (ψ.trans ⟨Sum.inl, Sum.inl_injective⟩) := by
  intro x hx x' hx' hxx'
  have h := (sat_composeNet_iff φ G).1 hx
  have h' := (sat_composeNet_iff φ G).1 hx'
  have hmem (y : ComposeEdge W G → Bool) (hy : ∀ k, (G k).net.Sat (section_ G y k) ∧
      section_ G y k ∘ (G k).ι = (y ∘ .inl) ∘ φ k) (k : K) : (y ∘ .inl) ∘ φ k ∈ L k := by
    rw [← (hy k).2]
    exact (G k).encodes.comp_mem (hy k).1
  have hW : x ∘ Sum.inl = x' ∘ Sum.inl :=
    hdet _ _ (hmem x h) (hmem x' h') hxx'
  funext e
  rcases e with e | ⟨k, e⟩
  · exact congrFun hW e
  · have := (hG k).injOn (h k).1 (h' k).1 (by
      simp only
      rw [(h k).2, (h' k).2, hW])
    exact congrFun this e

omit [Fintype W] in
theorem composeNet_totalInc :
    (composeNet φ G).totalInc ≤ 4 * ∑ k, Fintype.card (G k).E := by
  classical
  simp only [CNet.totalInc, Fintype.sum_sum_type, Fintype.sum_sigma, composeNet, Sum.elim_inl,
    Sum.elim_inr, card_map]
  have h₁ (k : K) : ∑ v, ((G k).net.inc v).card ≤ 2 * Fintype.card (G k).E :=
    BTN.sum_card_inc_le _
  have h₂ (k : K) : ∑ _i : I k, ({Sum.inr ⟨k, (G k).ι _i⟩, Sum.inl (φ k _i)} :
      Finset (ComposeEdge W G)).card ≤ 2 * Fintype.card (G k).E := by
    calc _ ≤ ∑ _i : I k, 2 := sum_le_sum fun i _ ↦ card_le_two
      _ = 2 * Fintype.card (I k) := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ 2 * Fintype.card (G k).E :=
          Nat.mul_le_mul_left _ (Fintype.card_le_of_embedding (G k).ι)
  calc _ ≤ ∑ k, 2 * Fintype.card (G k).E + ∑ k, 2 * Fintype.card (G k).E :=
        add_le_add (sum_le_sum fun k _ ↦ h₁ k) (sum_le_sum fun k _ ↦ h₂ k)
    _ = 4 * ∑ k, Fintype.card (G k).E := by rw [← mul_sum]; ring

omit [Fintype W] in
theorem composeNet_maxInc {δ : ℕ} (hδ : 2 ≤ δ) (hG : ∀ k, (G k).net.degree ≤ δ) :
    (composeNet φ G).maxInc ≤ δ := by
  classical
  rw [CNet.maxInc_le_iff]
  rintro (⟨k, v⟩ | ⟨k, i⟩)
  · simp only [composeNet, Sum.elim_inl, card_map]
    exact ((G k).net.card_inc_le_degree v).trans (hG k)
  · exact card_le_two.trans hδ

end Compose

variable {J W K : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
  (ψ : J ↪ W) {I : K → Type} [∀ k, Fintype (I k)] (φ : ∀ k, I k → W)
  {L : ∀ k, Set (I k → Bool)} {s : K → ℝ} {δ : ℝ}

private theorem compose_bounds (G : ∀ k, Encoding (I k) (L k))
    (hs : ∀ k, ((G k).net.numEdges : ℝ) ≤ s k) (hδG : ∀ k, ((G k).net.degree : ℝ) ≤ δ)
    (hδ : 3 ≤ δ) :
    (Fintype.card (ComposeEdge W G) + 2 * (composeNet φ G).totalInc : ℝ) ≤
        Fintype.card W + 9 * ∑ k, s k ∧
      (max (composeNet φ G).maxInc 3 : ℝ) ≤ δ := by
  classical
  have hE : (Fintype.card (ComposeEdge W G) : ℝ) =
      Fintype.card W + ∑ k, (Fintype.card (G k).E : ℝ) := by
    simp [ComposeEdge, Fintype.card_sum, Fintype.card_sigma]
  have hsk (k : K) : (Fintype.card (G k).E : ℝ) ≤ s k := by
    have := hs k
    rwa [BTN.numEdges, Nat.card_eq_fintype_card] at this
  have htot : ((composeNet φ G).totalInc : ℝ) ≤ 4 * ∑ k, (Fintype.card (G k).E : ℝ) := by
    exact_mod_cast composeNet_totalInc φ G
  refine ⟨?_, ?_⟩
  · rw [hE]
    have := sum_le_sum fun k (_ : k ∈ univ) ↦ hsk k
    linarith
  · -- The degree bound: `δ ≥ 3` and every gadget has degree at most `δ`.
    obtain ⟨n, hn, hnδ⟩ : ∃ n : ℕ, 3 ≤ n ∧ (n : ℝ) ≤ δ ∧ ∀ k, (G k).net.degree ≤ n := by
      refine ⟨⌊δ⌋₊, ?_, Nat.floor_le (by linarith), fun k ↦ Nat.le_floor (hδG k)⟩
      exact Nat.le_floor (by exact_mod_cast hδ)
    have := composeNet_maxInc φ G (by omega) hnδ.2
    have : (max (composeNet φ G).maxInc 3 : ℕ) ≤ n := max_le this hn
    calc (max (composeNet φ G).maxInc 3 : ℝ) = ((max (composeNet φ G).maxInc 3 : ℕ) : ℝ) := by
          push_cast
          rfl
      _ ≤ n := by exact_mod_cast this
      _ ≤ δ := hnδ.1

omit [DecidableEq W] [DecidableEq K] [∀ k, Fintype (I k)] in
/-- Composition retains an edge for every edge of each supplied gadget. -/
theorem composeEncoding_bounds [∀ k, Finite (I k)] (G : ∀ k, Encoding (I k) (L k))
    (hs : ∀ k, ((G k).net.numEdges : ℝ) ≤ s k)
    (hδG : ∀ k, ((G k).net.degree : ℝ) ≤ δ) (hδ : 3 ≤ δ) :
    ∃ H : Encoding J (composeLang ψ φ L),
      (∀ k, (G k).net.numEdges ≤ H.net.numEdges) ∧
      (H.net.numEdges : ℝ) ≤ Fintype.card W + 9 * ∑ k, s k ∧
      (H.net.degree : ℝ) ≤ δ := by
  classical
  let := fun k ↦ Fintype.ofFinite (I k)
  let M := composeNet φ G
  let H : Encoding J (composeLang ψ φ L) :=
    ⟨M.toBTN, M.ιB (ψ.trans Function.Embedding.inl),
      M.encodes_toBTN (composeNet_encodes ψ φ G)⟩
  have hb := compose_bounds φ G hs hδG hδ
  refine ⟨H, ?_, ?_, ?_⟩
  · intro k
    exact Nat.card_le_card_of_injective
      (fun e : (G k).E ↦ (Sum.inl (Sum.inr ⟨k, e⟩) : H.E))
      (fun _ _ he ↦ by cases he; rfl)
  · change (M.toBTN.numEdges : ℝ) ≤ _
    rw [M.numEdges_toBTN, Nat.card_eq_fintype_card]
    push_cast
    exact hb.1
  · exact (show (H.net.degree : ℝ) ≤ (max M.maxInc 3 : ℝ) by exact_mod_cast M.degree_toBTN).trans
      hb.2

omit [DecidableEq W] [DecidableEq K] [∀ k, Fintype (I k)] in
/-- **Composing gadgets.** -/
theorem HasEncoding.compose [∀ k, Finite (I k)] (h : ∀ k, HasEncoding (L k) (s k) δ)
    (hδ : 3 ≤ δ) :
    HasEncoding (composeLang ψ φ L) (Fintype.card W + 9 * ∑ k, s k) δ := by
  classical
  choose G hs hδG using h
  obtain ⟨H, _, hsize, hdegree⟩ := composeEncoding_bounds ψ φ G hs hδG hδ
  exact ⟨H, hsize, hdegree⟩

omit [DecidableEq W] [DecidableEq K] [∀ k, Fintype (I k)] in
/-- **Composing gadgets**, parsimonious case: the gadgets are parsimonious and the global bits
are determined by the interface. -/
theorem HasParsimoniousEncoding.compose [∀ k, Finite (I k)]
    (h : ∀ k, HasParsimoniousEncoding (L k) (s k) δ) (hδ : 3 ≤ δ)
    (hdet : ∀ x x' : W → Bool, (∀ k, x ∘ φ k ∈ L k) → (∀ k, x' ∘ φ k ∈ L k) →
      x ∘ ψ = x' ∘ ψ → x = x') :
    HasParsimoniousEncoding (composeLang ψ φ L) (Fintype.card W + 9 * ∑ k, s k) δ := by
  classical
  let := fun k ↦ Fintype.ofFinite (I k)
  choose G hs hδG using h
  obtain ⟨b₁, b₂⟩ := compose_bounds φ (fun k ↦ (G k).toEncoding) hs hδG hδ
  exact ((composeNet φ fun k ↦ (G k).toEncoding).hasParsimoniousEncoding
    (composeNet_encodes ψ φ _) (composeNet_injOnSat ψ φ _ (fun k ↦ (G k).parsimonious) hdet)
    ).mono b₁ b₂

end ECDLog

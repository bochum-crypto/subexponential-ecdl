import ECDLog.BTN.Compose

/-!
# Gadgets

A thin layer over `ECDLog.HasEncoding.compose`: a *gadget* on global positions `W` is a language
on its own interface, wired to `W`. A family of gadgets defines the language of interface values
of global assignments that every gadget accepts ("composing gadgets" in Section 4.3 (Encoding for
Modular Arithmetic)).

Also: transport of encodings along interface equivalences, and constant words.
-/

namespace ECDLog

open Finset

/-- A gadget on global positions `W`: a language on its own finite interface, wired to the
global positions by `φ`. -/
structure Gadget (W : Type) where
  /-- The interface of the gadget. -/
  I : Type
  [instFintype : Fintype I]
  /-- The global position of each interface position. -/
  φ : I → W
  /-- The language the gadget checks. -/
  L : Set (I → Bool)

attribute [instance] Gadget.instFintype

namespace Gadget

variable {W J K : Type}

/-- The gadget accepts the global assignment `x`. -/
def Holds (g : Gadget W) (x : W → Bool) : Prop :=
  x ∘ g.φ ∈ g.L

/-- The language of a family of gadgets: interface values of global assignments that every
gadget accepts. -/
def lang (ψ : J ↪ W) (g : K → Gadget W) : Set (J → Bool) :=
  {w | ∃ x : W → Bool, x ∘ ψ = w ∧ ∀ k, (g k).Holds x}

/-- Rewiring a gadget along a map of global positions. -/
def remap {W' : Type} (f : W → W') (g : Gadget W) : Gadget W' where
  I := g.I
  φ := f ∘ g.φ
  L := g.L

theorem holds_remap {W' : Type} (f : W → W') (g : Gadget W) (x : W' → Bool) :
    (g.remap f).Holds x ↔ g.Holds (x ∘ f) :=
  Iff.rfl

variable [Fintype W] [Fintype K] {s : K → ℝ} {δ : ℝ}

/-- **Composing gadgets.** -/
theorem hasEncoding_lang (ψ : J ↪ W) (g : K → Gadget W)
    (h : ∀ k, HasEncoding (g k).L (s k) δ) (hδ : 3 ≤ δ) :
    HasEncoding (lang ψ g) (Fintype.card W + 9 * ∑ k, s k) δ := by
  classical
  exact HasEncoding.compose ψ (fun k ↦ (g k).φ) h hδ

/-- **Composing gadgets**, parsimonious case. -/
theorem hasParsimoniousEncoding_lang (ψ : J ↪ W) (g : K → Gadget W)
    (h : ∀ k, HasParsimoniousEncoding (g k).L (s k) δ) (hδ : 3 ≤ δ)
    (hdet : ∀ x x' : W → Bool, (∀ k, (g k).Holds x) → (∀ k, (g k).Holds x') →
      x ∘ ψ = x' ∘ ψ → x = x') :
    HasParsimoniousEncoding (lang ψ g) (Fintype.card W + 9 * ∑ k, s k) δ := by
  classical
  exact HasParsimoniousEncoding.compose ψ (fun k ↦ (g k).φ) h hδ hdet

end Gadget

/-! ### Transport and constants -/

/-- Transporting an encoding along an equivalence of interfaces. -/
theorem HasParsimoniousEncoding.comap {I I' : Type} {L : Set (I → Bool)} {s δ : ℝ}
    (h : HasParsimoniousEncoding L s δ) (e : I' ≃ I) :
    HasParsimoniousEncoding {w | w ∘ e.symm ∈ L} s δ := by
  obtain ⟨G, hs, hδ⟩ := h
  have henc : G.net.Encodes (e.toEmbedding.trans G.ι) {w | w ∘ e.symm ∈ L} := ⟨fun w ↦ by
    rw [Set.mem_ofPred_eq, G.encodes.mem_iff]
    constructor
    · rintro ⟨x, hx, hxw⟩
      refine ⟨x, hx, funext fun i ↦ ?_⟩
      have := congrFun hxw (e i)
      simpa using this
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, funext fun i ↦ by simp⟩⟩
  refine ⟨⟨⟨G.net, _, henc⟩, ⟨henc, fun x hx x' hx' hxx' ↦ ?_⟩⟩, hs, hδ⟩
  refine G.parsimonious.injOn hx hx' (funext fun i ↦ ?_)
  have := congrFun hxx' (e.symm i)
  simpa using this

/-- A constant word has a parsimonious encoding with `3 |I|` edges and degree `3`. -/
theorem hasParsimoniousEncoding_const {I : Type} [Fintype I] (c : I → Bool) :
    HasParsimoniousEncoding ({c} : Set (I → Bool)) (3 * Fintype.card I) 3 := by
  classical
  have h := CNet.hasParsimoniousEncoding_ofScopes (t := 1) (fun i : I ↦ ![i])
    (fun i u ↦ u 0 = c i) (ι := Function.Embedding.refl I) (L := ({c} : Set (I → Bool)))
    (fun w ↦ ?_) (fun x _ x' _ h ↦ h)
  · refine h.mono (le_of_eq ?_) (by norm_num)
    push_cast
    ring
  · simp only [Set.mem_singleton_iff, CNet.sat_ofScopes, Function.Embedding.coe_refl,
      Function.comp_id]
    constructor
    · intro hw
      exact ⟨w, fun i ↦ by rw [hw]; rfl, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      funext i
      exact hx i

end ECDLog

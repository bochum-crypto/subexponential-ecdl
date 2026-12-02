import ECDLog.BTN.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bundled encodings and binary words

This file packages a BTN together with its interface into a structure
`ECDLog.Encoding I L`, so that "the language `L` has an encoding with at most `s` edges and
degree at most `δ`" is the proposition `ECDLog.HasEncoding L s δ`. All size statements of the
paper (Lemma 2, Theorem 3 (Integer multiplication network), Lemma 8, Corollary 1 (Arithmetic circuit
satisfiability), Lemma 11 (Decomposition search), and point addition for Corollary 2 (Elliptic
curves)) are phrased with it.

Running time is not modelled: in particular, polynomial-time computability of the vertex
predicates is not part of these statements.

It also fixes the binary reading of words, `ECDLog.ofBits`, least significant bit first.

## Main definitions

* `ECDLog.Encoding`, `ECDLog.ParsimoniousEncoding`: a network with an interface encoding `L`.
* `ECDLog.HasEncoding`, `ECDLog.HasParsimoniousEncoding`: existence with size bounds.
* `ECDLog.ofBits`: the natural number `∑ wᵢ 2ⁱ` of a word `w : Fin d → Bool`.
* `ECDLog.toBits`: the `d`-bit word of a natural number.
-/

namespace ECDLog

/-- A BTN together with interface edges through which it encodes `L`. -/
structure Encoding (I : Type) (L : Set (I → Bool)) where
  /-- The network. -/
  net : BTN
  /-- The interface edges. -/
  ι : I ↪ net.E
  /-- The network encodes `L` through `ι`. -/
  encodes : net.Encodes ι L

/-- A BTN together with interface edges through which it parsimoniously encodes `L`. -/
structure ParsimoniousEncoding (I : Type) (L : Set (I → Bool)) extends Encoding I L where
  /-- The encoding is parsimonious. -/
  parsimonious : net.EncodesParsimoniously ι L

/-- The vertices of the underlying network. -/
abbrev Encoding.V {I : Type} {L : Set (I → Bool)} (G : Encoding I L) := G.net.V

/-- The edges of the underlying network. -/
abbrev Encoding.E {I : Type} {L : Set (I → Bool)} (G : Encoding I L) := G.net.E

/-- `L` has an encoding with at most `s` edges and degree at most `δ`. -/
def HasEncoding {I : Type} (L : Set (I → Bool)) (s δ : ℝ) : Prop :=
  ∃ G : Encoding I L, (G.net.numEdges : ℝ) ≤ s ∧ (G.net.degree : ℝ) ≤ δ

/-- `L` has a parsimonious encoding with at most `s` edges and degree at most `δ`. -/
def HasParsimoniousEncoding {I : Type} (L : Set (I → Bool)) (s δ : ℝ) : Prop :=
  ∃ G : ParsimoniousEncoding I L, (G.net.numEdges : ℝ) ≤ s ∧ (G.net.degree : ℝ) ≤ δ

theorem HasParsimoniousEncoding.hasEncoding {I : Type} {L : Set (I → Bool)} {s δ : ℝ}
    (h : HasParsimoniousEncoding L s δ) : HasEncoding L s δ :=
  let ⟨G, hs, hδ⟩ := h
  ⟨G.toEncoding, hs, hδ⟩

theorem HasEncoding.mono {I : Type} {L : Set (I → Bool)} {s s' δ δ' : ℝ}
    (h : HasEncoding L s δ) (hs : s ≤ s') (hδ : δ ≤ δ') : HasEncoding L s' δ' :=
  let ⟨G, h₁, h₂⟩ := h
  ⟨G, h₁.trans hs, h₂.trans hδ⟩

theorem HasParsimoniousEncoding.mono {I : Type} {L : Set (I → Bool)} {s s' δ δ' : ℝ}
    (h : HasParsimoniousEncoding L s δ) (hs : s ≤ s') (hδ : δ ≤ δ') :
    HasParsimoniousEncoding L s' δ' :=
  let ⟨G, h₁, h₂⟩ := h
  ⟨G, h₁.trans hs, h₂.trans hδ⟩

/-! ### Binary words -/

/-- The natural number with binary digits `w`, least significant bit first. -/
def ofBits {d : ℕ} (w : Fin d → Bool) : ℕ :=
  ∑ i, (w i).toNat * 2 ^ i.val

/-- The `d` least significant binary digits of `n`. -/
def toBits (d n : ℕ) : Fin d → Bool :=
  fun i ↦ n.testBit i

@[simp]
theorem ofBits_zero (w : Fin 0 → Bool) : ofBits w = 0 := by
  simp [ofBits]

/-- Peeling off the least significant bit. -/
theorem ofBits_succ {d : ℕ} (w : Fin (d + 1) → Bool) :
    ofBits w = (w 0).toNat + 2 * ofBits (Fin.tail w) := by
  simp only [ofBits, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Fin.tail, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Peeling off the most significant bit. -/
theorem ofBits_castSucc {d : ℕ} (w : Fin (d + 1) → Bool) :
    ofBits w = ofBits (Fin.init w) + (w (Fin.last d)).toNat * 2 ^ d := by
  simp only [ofBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.init]

theorem ofBits_lt_two_pow {d : ℕ} (w : Fin d → Bool) : ofBits w < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ofBits_succ, pow_succ]
    have := ih (Fin.tail w)
    have : (w 0).toNat ≤ 1 := Bool.toNat_le _
    omega

theorem ofBits_toBits {d n : ℕ} (h : n < 2 ^ d) : ofBits (toBits d n) = n := by
  induction d generalizing n with
  | zero => simp at h; simp [h]
  | succ d ih =>
    rw [ofBits_succ]
    have htail : Fin.tail (toBits (d + 1) n) = toBits d (n / 2) := by
      funext i
      simp [Fin.tail, toBits, Nat.testBit_succ]
    rw [htail, ih (by rw [pow_succ] at h; omega)]
    simp only [toBits, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem toBits_ofBits {d : ℕ} (w : Fin d → Bool) : toBits d (ofBits w) = w := by
  induction d with
  | zero => funext i; exact i.elim0
  | succ d ih =>
    funext i
    rw [ofBits_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [toBits, Fin.val_zero, Nat.testBit_zero]
      cases w 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [toBits, Fin.val_succ, Nat.testBit_succ]
      have : ((w 0).toNat + 2 * ofBits (Fin.tail w)) / 2 = ofBits (Fin.tail w) := by
        have : (w 0).toNat ≤ 1 := Bool.toNat_le _
        omega
      rw [this]
      exact congrFun (ih (Fin.tail w)) j

theorem ofBits_injective {d : ℕ} : Function.Injective (ofBits (d := d)) := fun w w' h ↦ by
  rw [← toBits_ofBits w, ← toBits_ofBits w', h]

theorem ofBits_eq_sum_range {d : ℕ} (w : Fin d → Bool) :
    ofBits w = ∑ i ∈ Finset.range d,
      (if h : i < d then (w ⟨i, h⟩).toNat else 0) * 2 ^ i := by
  rw [ofBits, ← Fin.sum_univ_eq_sum_range]
  simp

/-- **Carry chains.** If `f i + c i = z i + B c (i+1)` for `i < n`, then the carries
telescope: `∑ f i Bⁱ + c 0 = ∑ z i Bⁱ + c n Bⁿ`. -/
theorem sum_add_carry {B n : ℕ} {f z c : ℕ → ℕ}
    (h : ∀ i < n, f i + c i = z i + B * c (i + 1)) :
    ∑ i ∈ Finset.range n, f i * B ^ i + c 0 = ∑ i ∈ Finset.range n, z i * B ^ i + c n * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_right_comm,
      ih fun i hi ↦ h i (by omega), pow_succ]
    have := h n (by omega)
    calc ∑ i ∈ Finset.range n, z i * B ^ i + c n * B ^ n + f n * B ^ n
        = ∑ i ∈ Finset.range n, z i * B ^ i + (f n + c n) * B ^ n := by ring
      _ = _ := by rw [this]; ring

end ECDLog

import ECDLog.BTN.Scoped
import ECDLog.BTN.Encoding
import ECDLog.Mult.DFT
import Mathlib.Tactic.DeriveFintype

/-!
# The multiplication network

The BTN of Section 4.2 ("The vertices"), for abstract parameters
`d, k, J, L₁, L₂, n` (`ECDLog.MulNet.Prm`). Every vertex reads a grid of `2 × L₂` word slots of
`J + 1` bits each (port `0`: inputs, port `1`: outputs); unused slots read the constant `0`.

Vertices (`ECDLog.MulNet.Vert`):
* `inl (τ, j₂)`: stage 1 of transform `τ` (`0`: forward of `a`, `1`: forward of `b`,
  `2`: inverse), vertex `F_{j₂}`;
* `inr (inl (τ, t₁))`: stage 2 of transform `τ`, vertex `G_{t₁}`;
* `inr (inr (inl t))`: the pointwise product `Π_t`;
* `inr (inr (inr ℓ))`: the carry vertex `K_ℓ`.

Internal words (`ECDLog.MulNet.Kind`), each indexed by `m < L`: the stage-1 outputs `y τ`
(`y_{j₂,t₁}` at `m = j₂ L₁ + t₁`), the transform outputs `out τ` (`ã`, `b̃` and `c`), the
products `prod` (`c̃`) and the carries `carry` (`κ_{m+1}`).

Unlike the paper, carries and carry vertices exist for all `ℓ < L` rather than `ℓ < 2n`; the
extra ones are forced to `0`. This keeps exactly `8 L` words.

## Main results

* `ECDLog.MulNet.sat_net_iff`: the satisfying assignments, in terms of word values.
* `ECDLog.MulNet.numEdges_net`, `ECDLog.MulNet.degree_net_le`: `4d + 8L(J+1)` edges and degree
  at most `2 L₂ (J + 1)`.
-/

namespace ECDLog

namespace MulNet

open Finset

/-- The parameters of the multiplication network. -/
structure Prm where
  /-- The bit length of the factors. -/
  d : ℕ
  /-- The limb width. -/
  k : ℕ
  /-- The ring is `ℤ/(2^J + 1)`. -/
  J : ℕ
  /-- The first factor of the transform length. -/
  L₁ : ℕ
  /-- The second factor of the transform length. -/
  L₂ : ℕ
  /-- The number of limbs. -/
  n : ℕ

namespace Prm

variable (P : Prm)

/-- The transform length `L = L₁ L₂`. -/
def L : ℕ := P.L₁ * P.L₂

/-- The ring `ℤ/(2^J + 1)`. -/
abbrev R : Type := ZMod (2 ^ P.J + 1)

/-- The root of unity `ω = 2^{2J/L}`. -/
def ω : P.R := 2 ^ (2 * P.J / P.L)

/-- The root of transform `τ`: `ω` for the forward transforms, `ω^{L-1} = ω⁻¹` for the
inverse one. -/
def root (τ : Fin 3) : P.R := if τ = 2 then P.ω ^ (P.L - 1) else P.ω

/-- The scaling of transform `τ`: `1` for the forward transforms, `L⁻¹` for the inverse one. -/
def scale (τ : Fin 3) : P.R := if τ = 2 then (P.L : P.R)⁻¹ else 1

end Prm

/-- The kinds of internal words. -/
inductive Kind
  /-- The stage-1 outputs of transform `τ`. -/
  | y (τ : Fin 3)
  /-- The outputs of transform `τ`: `ã`, `b̃`, and the convolution `c`. -/
  | out (τ : Fin 3)
  /-- The pointwise products `c̃`. -/
  | prod
  /-- The carries. -/
  | carry
  deriving DecidableEq, Fintype

theorem card_kind : Fintype.card Kind = 8 := rfl

variable (P : Prm)

/-- The interface: `a`, `b` and `z`. -/
abbrev Iface : Type := Fin P.d ⊕ Fin P.d ⊕ Fin (2 * P.d)

/-- The edges: interface bits and the bits of `8 L` internal words of `J + 1` bits. -/
abbrev Edge : Type := Iface P ⊕ Kind × Fin P.L × Fin (P.J + 1)

/-- The vertices: two stages of three transforms, products and carries. -/
abbrev Vert : Type := (Fin 3 × Fin P.L₂) ⊕ (Fin 3 × Fin P.L₁) ⊕ Fin P.L ⊕ Fin P.L

/-- The slots read by a vertex: two ports of `L₂` words of `J + 1` bits. -/
abbrev Slot : Type := Fin 2 × Fin P.L₂ × Fin (P.J + 1)

/-! ### Slots -/

/-- Bit `b` of limb `m` (of width `k`) of a `D`-bit word, if it exists. -/
def limbBit (D m : ℕ) (b : Fin (P.J + 1)) : Option (Fin D) :=
  if h : b.val < P.k ∧ m * P.k + b < D then some ⟨m * P.k + b, h.2⟩ else none

/-- Bit `b` of the internal word `(κ, m)`, if `m < L`. -/
def wSlot (κ : Kind) (m : ℕ) (b : Fin (P.J + 1)) : Option (Edge P) :=
  if h : m < P.L then some (.inr (κ, ⟨m, h⟩, b)) else none

/-- Bit `b` of limb `m` of `a`. -/
def aSlot (m : ℕ) (b : Fin (P.J + 1)) : Option (Edge P) :=
  (limbBit P P.d m b).map fun i ↦ .inl (.inl i)

/-- Bit `b` of limb `m` of `b`. -/
def bSlot (m : ℕ) (b : Fin (P.J + 1)) : Option (Edge P) :=
  (limbBit P P.d m b).map fun i ↦ .inl (.inr (.inl i))

/-- Bit `b` of limb `m` of `z`. -/
def zSlot (m : ℕ) (b : Fin (P.J + 1)) : Option (Edge P) :=
  (limbBit P (2 * P.d) m b).map fun i ↦ .inl (.inr (.inr i))

/-- Bit `b` of input `m` of transform `τ`: limbs of `a`, of `b`, and the products. -/
def inSlot (τ : Fin 3) (m : ℕ) (b : Fin (P.J + 1)) : Option (Edge P) :=
  if τ = 0 then aSlot P m b else if τ = 1 then bSlot P m b else wSlot P .prod m b

/-- The scopes of the vertices. -/
def sc : Vert P → Slot P → Option (Edge P)
  | .inl (τ, j₂), (p, j, b) =>
    if j.val < P.L₁ then
      if p = 0 then inSlot P τ (P.L₂ * j.val + j₂.val) b
      else wSlot P (.y τ) (j₂.val * P.L₁ + j.val) b
    else none
  | .inr (.inl (τ, t₁)), (p, j, b) =>
    if p = 0 then wSlot P (.y τ) (j.val * P.L₁ + t₁.val) b
    else wSlot P (.out τ) (t₁.val + P.L₁ * j.val) b
  | .inr (.inr (.inl t)), (p, j, b) =>
    if j.val = 0 then (if p = 0 then wSlot P (.out 0) t b else wSlot P .prod t b)
    else if j.val = 1 ∧ p = 0 then wSlot P (.out 1) t b else none
  | .inr (.inr (.inr ℓ)), (p, j, b) =>
    if j.val = 0 then (if p = 0 then wSlot P (.out 2) ℓ b else zSlot P ℓ b)
    else if j.val = 1 then
      (if p = 0 then (if ℓ.val = 0 then none else wSlot P .carry (ℓ.val - 1) b)
        else wSlot P .carry ℓ b)
    else none

/-! ### Endpoints -/

/-- The first endpoint of an edge. -/
def end₁ : Edge P → Option (Vert P)
  | .inl (.inl i) =>
    if h : 0 < P.L₂ then some (.inl (0, ⟨i.val / P.k % P.L₂, Nat.mod_lt _ h⟩)) else none
  | .inl (.inr (.inl i)) =>
    if h : 0 < P.L₂ then some (.inl (1, ⟨i.val / P.k % P.L₂, Nat.mod_lt _ h⟩)) else none
  | .inl (.inr (.inr i)) =>
    if h : i.val / P.k < P.L then some (.inr (.inr (.inr ⟨i.val / P.k, h⟩))) else none
  | .inr (.y τ, m, _) =>
    if h : m.val / P.L₁ < P.L₂ then some (.inl (τ, ⟨m.val / P.L₁, h⟩)) else none
  | .inr (.out τ, t, _) =>
    if h : 0 < P.L₁ then some (.inr (.inl (τ, ⟨t.val % P.L₁, Nat.mod_lt _ h⟩))) else none
  | .inr (.prod, t, _) => some (.inr (.inr (.inl t)))
  | .inr (.carry, m, _) => some (.inr (.inr (.inr m)))

/-- The second endpoint of an edge. -/
def end₂ : Edge P → Option (Vert P)
  | .inl _ => none
  | .inr (.y τ, m, _) =>
    if h : 0 < P.L₁ then some (.inr (.inl (τ, ⟨m.val % P.L₁, Nat.mod_lt _ h⟩))) else none
  | .inr (.out τ, t, _) =>
    if τ = 2 then some (.inr (.inr (.inr t))) else some (.inr (.inr (.inl t)))
  | .inr (.prod, t, _) =>
    if h : 0 < P.L₂ then some (.inl (2, ⟨t.val % P.L₂, Nat.mod_lt _ h⟩)) else none
  | .inr (.carry, m, _) =>
    if h : m.val + 1 < P.L then some (.inr (.inr (.inr ⟨m.val + 1, h⟩))) else none

/-- The endpoints of an edge. -/
def ends (e : Edge P) : Finset (Vert P) :=
  (end₁ P e).toFinset ∪ (end₂ P e).toFinset

variable {P}

theorem mem_ends_iff {v : Vert P} {e : Edge P} :
    v ∈ ends P e ↔ end₁ P e = some v ∨ end₂ P e = some v := by
  simp [ends]

theorem mem_ends_of_wSlot {κ : Kind} {m : ℕ} {b : Fin (P.J + 1)} {e : Edge P} {v : Vert P}
    (h : wSlot P κ m b = some e)
    (hv : ∀ hm : m < P.L, end₁ P (.inr (κ, ⟨m, hm⟩, b)) = some v ∨
      end₂ P (.inr (κ, ⟨m, hm⟩, b)) = some v) : v ∈ ends P e := by
  unfold wSlot at h
  split_ifs at h with hm
  cases h
  exact mem_ends_iff.2 (hv hm)

theorem limbBit_eq_some {D m : ℕ} {b : Fin (P.J + 1)} {i : Fin D}
    (h : limbBit P D m b = some i) : b.val < P.k ∧ i.val = m * P.k + b := by
  unfold limbBit at h
  split_ifs at h with hb
  cases h
  exact ⟨hb.1, rfl⟩

theorem div_mod_limb {m j : ℕ} {b : Fin (P.J + 1)} (hb : b.val < P.k) (hj : j < P.L₂) (i : ℕ) :
    (P.L₂ * i + j) * P.k + b = m → m / P.k % P.L₂ = j := by
  rintro rfl
  have hk : 0 < P.k := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, zero_add,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem mem_ends (v : Vert P) (s : Slot P) (e : Edge P) (h : sc P v s = some e) :
    v ∈ ends P e := by
  obtain ⟨p, j, b⟩ := s
  rcases v with ⟨τ, j₂⟩ | ⟨τ, t₁⟩ | t | ℓ
  · -- Stage 1.
    simp only [sc] at h
    split_ifs at h with hj hp
    · unfold inSlot at h
      split_ifs at h with h0 h1
      · subst h0
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hb, hi'⟩ := limbBit_eq_some hi
        refine mem_ends_iff.2 (Or.inl ?_)
        have := div_mod_limb hb j₂.2 j hi'.symm
        simp only [end₁, Nat.zero_lt_of_lt j₂.2, ↓reduceDIte]
        simp [this]
      · subst h1
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hb, hi'⟩ := limbBit_eq_some hi
        refine mem_ends_iff.2 (Or.inl ?_)
        have := div_mod_limb hb j₂.2 j hi'.symm
        simp only [end₁, Nat.zero_lt_of_lt j₂.2, ↓reduceDIte]
        simp [this]
      · refine mem_ends_of_wSlot h fun hm ↦ Or.inr ?_
        have hτ : τ = 2 := by omega
        subst hτ
        have : (P.L₂ * j.val + j₂.val) % P.L₂ = j₂.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
        simp only [end₂, Nat.zero_lt_of_lt j₂.2, ↓reduceDIte]
        simp [this]
    · refine mem_ends_of_wSlot h fun hm ↦ Or.inl ?_
      have : (j₂.val * P.L₁ + j.val) / P.L₁ = j₂.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
      simp only [end₁, this, j₂.2, ↓reduceDIte]
  · -- Stage 2.
    simp only [sc] at h
    split_ifs at h with hp
    · refine mem_ends_of_wSlot h fun hm ↦ Or.inr ?_
      have : (j.val * P.L₁ + t₁.val) % P.L₁ = t₁.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t₁.2]
      simp only [end₂, Nat.zero_lt_of_lt t₁.2, ↓reduceDIte]
      simp [this]
    · refine mem_ends_of_wSlot h fun hm ↦ Or.inl ?_
      have : (t₁.val + P.L₁ * j.val) % P.L₁ = t₁.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t₁.2]
      simp only [end₁, Nat.zero_lt_of_lt t₁.2, ↓reduceDIte]
      simp [this]
  · -- Products.
    simp only [sc] at h
    split_ifs at h with h0 hp h1
    · exact mem_ends_of_wSlot h fun hm ↦ Or.inr (by simp [end₂])
    · exact mem_ends_of_wSlot h fun hm ↦ Or.inl (by simp [end₁])
    · exact mem_ends_of_wSlot h fun hm ↦ Or.inr (by simp [end₂])
  · -- Carries.
    simp only [sc] at h
    split_ifs at h with h0 hp hℓ h1 hp'
    · exact mem_ends_of_wSlot h fun hm ↦ Or.inr (by simp [end₂])
    · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hb, hi'⟩ := limbBit_eq_some hi
      refine mem_ends_iff.2 (Or.inl ?_)
      have : i.val / P.k = ℓ.val := by
        rw [hi', Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb,
          zero_add]
      simp only [end₁, this, ℓ.2, ↓reduceDIte]
    · refine mem_ends_of_wSlot h fun hm ↦ Or.inr ?_
      have : ℓ.val - 1 + 1 = ℓ.val := by omega
      simp only [end₂, this, ℓ.2, ↓reduceDIte]
    · exact mem_ends_of_wSlot h fun hm ↦ Or.inl (by simp [end₁])

/-! ### Values and checks -/

variable (P)

/-- The value of word `p, j` of a vertex's view, `0` outside the grid. -/
def gridVal (u : Slot P → Bool) (p : Fin 2) (j : ℕ) : ℕ :=
  if h : j < P.L₂ then ofBits fun b ↦ u (p, ⟨j, h⟩, b) else 0

/-- The checks of the vertices. -/
def chk : Vert P → (Slot P → Bool) → Prop
  | .inl (τ, j₂), u => ∀ t₁ < P.L₁, gridVal P u 1 t₁ =
      (P.root τ ^ (j₂.val * t₁) *
        ∑ j₁ ∈ range P.L₁, (P.root τ ^ P.L₂) ^ (j₁ * t₁) * (gridVal P u 0 j₁ : P.R)).val
  | .inr (.inl (τ, _)), u => ∀ t₂ < P.L₂, gridVal P u 1 t₂ =
      (P.scale τ *
        ∑ j₂ ∈ range P.L₂, (P.root τ ^ P.L₁) ^ (j₂ * t₂) * (gridVal P u 0 j₂ : P.R)).val
  | .inr (.inr (.inl _)), u => gridVal P u 1 0 = ((gridVal P u 0 0 : P.R) * gridVal P u 0 1).val
  | .inr (.inr (.inr ℓ)), u =>
      gridVal P u 0 0 + gridVal P u 0 1 = gridVal P u 1 0 + 2 ^ P.k * gridVal P u 1 1 ∧
        (ℓ.val + 1 = P.L → gridVal P u 1 1 = 0)

theorem card_ends_le (e : Edge P) : (ends P e).card ≤ 2 :=
  BTN.card_toFinset_union_le _ _

/-- The multiplication network. -/
@[reducible]
def net : BTN :=
  BTN.ofScopes (sc P) (chk P) (ends P) (card_ends_le P) mem_ends

/-- The value read through the bit slots `o`. -/
def slotVal (x : Edge P → Bool) (o : Fin (P.J + 1) → Option (Edge P)) : ℕ :=
  ofBits fun b ↦ (o b).elim false x

/-- The value of the internal word `(κ, m)`, `0` for `m ≥ L`. -/
def wv (x : Edge P → Bool) (κ : Kind) (m : ℕ) : ℕ :=
  slotVal P x (wSlot P κ m)

/-- The value of input `m` of transform `τ`. -/
def inv (x : Edge P → Bool) (τ : Fin 3) (m : ℕ) : ℕ :=
  slotVal P x (inSlot P τ m)

/-- The value of limb `m` of `z`. -/
def zv (x : Edge P → Bool) (m : ℕ) : ℕ :=
  slotVal P x (zSlot P m)

variable {P}

theorem slotVal_none (x : Edge P → Bool) : slotVal P x (fun _ ↦ none) = 0 := by
  simp [slotVal, ofBits]

theorem gridVal_view {x : Edge P → Bool} {v : Vert P} {p : Fin 2} {j : ℕ} (hj : j < P.L₂) :
    gridVal P (fun s ↦ (sc P v s).elim false x) p j =
      slotVal P x (fun b ↦ sc P v (p, ⟨j, hj⟩, b)) := by
  simp only [gridVal, hj, ↓reduceDIte, slotVal]

/-! ### The satisfying assignments -/

variable {x : Edge P → Bool}

theorem chk_stage₁_iff (hL : P.L₁ ≤ P.L₂) (τ : Fin 3) (j₂ : Fin P.L₂) :
    chk P (.inl (τ, j₂)) (fun s ↦ (sc P (.inl (τ, j₂)) s).elim false x) ↔
      ∀ t₁ < P.L₁, wv P x (.y τ) (j₂.val * P.L₁ + t₁) =
        (P.root τ ^ (j₂.val * t₁) * ∑ j₁ ∈ range P.L₁,
          (P.root τ ^ P.L₂) ^ (j₁ * t₁) * (inv P x τ (P.L₂ * j₁ + j₂.val) : P.R)).val := by
  have hin (j₁ : ℕ) (h : j₁ < P.L₁) :
      gridVal P (fun s ↦ (sc P (.inl (τ, j₂)) s).elim false x) 0 j₁ =
        inv P x τ (P.L₂ * j₁ + j₂.val) := by
    rw [gridVal_view (h.trans_le hL), inv]
    simp [sc, h]
  have hout (t₁ : ℕ) (h : t₁ < P.L₁) :
      gridVal P (fun s ↦ (sc P (.inl (τ, j₂)) s).elim false x) 1 t₁ =
        wv P x (.y τ) (j₂.val * P.L₁ + t₁) := by
    rw [gridVal_view (h.trans_le hL), wv]
    simp [sc, h]
  simp only [chk]
  refine forall₂_congr fun t₁ ht₁ ↦ ?_
  rw [hout t₁ ht₁, sum_congr rfl fun j₁ hj₁ ↦ by rw [hin j₁ (mem_range.1 hj₁)]]

theorem chk_stage₂_iff (τ : Fin 3) (t₁ : Fin P.L₁) :
    chk P (.inr (.inl (τ, t₁))) (fun s ↦ (sc P (.inr (.inl (τ, t₁))) s).elim false x) ↔
      ∀ t₂ < P.L₂, wv P x (.out τ) (t₁.val + P.L₁ * t₂) =
        (P.scale τ * ∑ j₂ ∈ range P.L₂,
          (P.root τ ^ P.L₁) ^ (j₂ * t₂) * (wv P x (.y τ) (j₂ * P.L₁ + t₁.val) : P.R)).val := by
  have hin (j₂ : ℕ) (h : j₂ < P.L₂) :
      gridVal P (fun s ↦ (sc P (.inr (.inl (τ, t₁))) s).elim false x) 0 j₂ =
        wv P x (.y τ) (j₂ * P.L₁ + t₁.val) := by
    rw [gridVal_view h, wv]
    simp [sc]
  have hout (t₂ : ℕ) (h : t₂ < P.L₂) :
      gridVal P (fun s ↦ (sc P (.inr (.inl (τ, t₁))) s).elim false x) 1 t₂ =
        wv P x (.out τ) (t₁.val + P.L₁ * t₂) := by
    rw [gridVal_view h, wv]
    simp [sc]
  simp only [chk]
  refine forall₂_congr fun t₂ ht₂ ↦ ?_
  rw [hout t₂ ht₂, sum_congr rfl fun j₂ hj₂ ↦ by rw [hin j₂ (mem_range.1 hj₂)]]

theorem chk_prod_iff (h2 : 2 ≤ P.L₂) (t : Fin P.L) :
    chk P (.inr (.inr (.inl t))) (fun s ↦ (sc P (.inr (.inr (.inl t))) s).elim false x) ↔
      wv P x .prod t = ((wv P x (.out 0) t : P.R) * wv P x (.out 1) t).val := by
  simp only [chk]
  rw [gridVal_view (by omega), gridVal_view (by omega), gridVal_view (by omega)]
  simp [sc, wv]

theorem chk_carry_iff (h2 : 2 ≤ P.L₂) (ℓ : Fin P.L) :
    chk P (.inr (.inr (.inr ℓ))) (fun s ↦ (sc P (.inr (.inr (.inr ℓ))) s).elim false x) ↔
      (wv P x (.out 2) ℓ + (if ℓ.val = 0 then 0 else wv P x .carry (ℓ.val - 1)) =
        zv P x ℓ + 2 ^ P.k * wv P x .carry ℓ) ∧
      (ℓ.val + 1 = P.L → wv P x .carry ℓ = 0) := by
  simp only [chk]
  rw [gridVal_view (by omega), gridVal_view (by omega), gridVal_view (by omega),
    gridVal_view (by omega)]
  have h1 : slotVal P x (fun b ↦ sc P (.inr (.inr (.inr ℓ))) (0, ⟨1, by omega⟩, b)) =
      if ℓ.val = 0 then 0 else wv P x .carry (ℓ.val - 1) := by
    split_ifs with hℓ
    · simp [sc, hℓ, slotVal_none]
    · simp [sc, hℓ, wv]
  rw [h1]
  simp [sc, wv, zv]

/-- **The satisfying assignments** of the multiplication network, in terms of word values. -/
theorem sat_net_iff (hL : P.L₁ ≤ P.L₂) (h2 : 2 ≤ P.L₂) :
    (net P).Sat x ↔
      (∀ τ (j₂ : Fin P.L₂), ∀ t₁ < P.L₁, wv P x (.y τ) (j₂.val * P.L₁ + t₁) =
        (P.root τ ^ (j₂.val * t₁) * ∑ j₁ ∈ range P.L₁,
          (P.root τ ^ P.L₂) ^ (j₁ * t₁) * (inv P x τ (P.L₂ * j₁ + j₂.val) : P.R)).val) ∧
      (∀ τ (t₁ : Fin P.L₁), ∀ t₂ < P.L₂, wv P x (.out τ) (t₁.val + P.L₁ * t₂) =
        (P.scale τ * ∑ j₂ ∈ range P.L₂,
          (P.root τ ^ P.L₁) ^ (j₂ * t₂) * (wv P x (.y τ) (j₂ * P.L₁ + t₁.val) : P.R)).val) ∧
      (∀ t : Fin P.L, wv P x .prod t = ((wv P x (.out 0) t : P.R) * wv P x (.out 1) t).val) ∧
      (∀ ℓ : Fin P.L,
        (wv P x (.out 2) ℓ + (if ℓ.val = 0 then 0 else wv P x .carry (ℓ.val - 1)) =
          zv P x ℓ + 2 ^ P.k * wv P x .carry ℓ) ∧
        (ℓ.val + 1 = P.L → wv P x .carry ℓ = 0)) := by
  refine BTN.sat_ofScopes.trans ?_
  simp only [Sum.forall, Prod.forall]
  simp only [chk_stage₁_iff hL, chk_stage₂_iff, chk_prod_iff h2, chk_carry_iff h2]

/-! ### Size -/

theorem numEdges_net : (net P).numEdges = 4 * P.d + 8 * P.L * (P.J + 1) := by
  rw [BTN.numEdges, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_kind]
  ring

theorem degree_net_le : (net P).degree ≤ 2 * P.L₂ * (P.J + 1) := by
  refine BTN.degree_ofScopes_le.trans_eq ?_
  simp [Fintype.card_prod, mul_assoc]

end MulNet

end ECDLog

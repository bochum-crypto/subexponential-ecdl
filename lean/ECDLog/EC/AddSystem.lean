import ECDLog.Encodings.ModArith
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod

/-!
# A constraint system for elliptic-curve point addition

The point-addition constraint system (Corollary 2 (Elliptic curves)), over the field `F = ZMod p`,
for a short Weierstrass curve `y² = x³ + a x + b`. A point is given by coordinates `(ι, x, y)`:
`(1, 0, 0)` for the identity, `(0, x, y)` for an affine point (`ECDLog.EC.coords`).

The system follows the proof of the corollary: validity checks for `P₁, P₂`, zero tests
(`a z = 0`, `a e = w`, `w + z = 1`, `z e = 0`, which force `z = [a = 0]` and `e = a⁻¹`), the five
selectors, the slope, and the multiplexer `Σ σᵢ · (candidate i)` that computes the coordinates
of `P₃`, which are then compared with the interface. Every auxiliary variable is computed by a
straight-line formula or a zero test, and is determined by `P₁, P₂`.

## Main results

* `ECDLog.EC.sys_iff`: the solutions of the system are exactly the intended values
  `ECDLog.EC.ia` for `P₁, P₂, P₁ + P₂`.
-/

namespace ECDLog

namespace EC

open ModConstraint

/-- The variables of the point-addition system. -/
inductive AV
  | ι (t : Fin 3) | x (t : Fin 3) | y (t : Fin 3)
  | zero | one | three | ca | cb
  | nι (t : Fin 2) | x2 (t : Fin 2) | x3 (t : Fin 2) | y2 (t : Fin 2) | ax (t : Fin 2)
  | r1 (t : Fin 2) | r2 (t : Fin 2) | r3 (t : Fin 2)
  | dx | zx | ex | t1 | sy | zy | ey | t2 | ty | zt | et | t3
  | s2 | c12 | nzx | nzy | s3a | s3 | s4 | s5
  | dy | L4 | tx | num | L5 | q4 | q5 | lam | l2 | sx | X3 | dX | mm | Y3 | s45
  | a1 | a2 | b1 | mι | ux1 | ux2 | ux4 | bx | mx | uy1 | uy2 | uy4 | by' | my
  deriving DecidableEq

namespace AV

/-- All variables, as a list. -/
def all : List AV :=
  (List.finRange 3).map ι ++ (List.finRange 3).map x ++ (List.finRange 3).map y ++
  [zero, one, three, ca, cb] ++
  (List.finRange 2).flatMap (fun t ↦ [nι t, x2 t, x3 t, y2 t, ax t, r1 t, r2 t, r3 t]) ++
  [dx, zx, ex, t1, sy, zy, ey, t2, ty, zt, et, t3, s2, c12, nzx, nzy, s3a, s3, s4, s5,
   dy, L4, tx, num, L5, q4, q5, lam, l2, sx, X3, dX, mm, Y3, s45,
   a1, a2, b1, mι, ux1, ux2, ux4, bx, mx, uy1, uy2, uy4, by', my]

instance : Fintype AV :=
  Fintype.ofList all fun v ↦ by cases v <;> simp [all]

end AV

/-- Coordinate `c` of point `t`. -/
def AV.pc (t c : Fin 3) : AV :=
  ![AV.ι t, AV.x t, AV.y t] c

/-- The validity checks of point `s` (with auxiliary variables indexed by `t`): `ι² = ι`,
`ι x = ι y = 0`, `(1 - ι)(y² - x³ - a x - b) = 0`. -/
def validCs (s : Fin 3) (t : Fin 2) : List (ModConstraint AV) :=
  [mul (.ι s) (.ι s) (.ι s), mul (.ι s) (.x s) .zero, mul (.ι s) (.y s) .zero,
   add (.nι t) (.ι s) .one, mul (.x s) (.x s) (.x2 t), mul (.x2 t) (.x s) (.x3 t),
   mul (.y s) (.y s) (.y2 t), mul .ca (.x s) (.ax t),
   add (.r1 t) (.x3 t) (.y2 t), add (.r2 t) (.ax t) (.r1 t), add (.r3 t) .cb (.r2 t),
   mul (.nι t) (.r3 t) .zero]

/-- The zero test of `a`: `a z = 0`, `a e = w`, `w + z = 1`, `z e = 0`. -/
def zeroTestCs (a z e w : AV) : List (ModConstraint AV) :=
  [mul a z .zero, mul a e w, add w z .one, mul z e .zero]

/-- The point-addition system, for the curve coefficients `a₄, a₆` (as residues). -/
def addCs (a₄ a₆ : ℕ) : List (ModConstraint AV) :=
  [const .zero 0, const .one 1, const .three 3, const .ca a₄, const .cb a₆] ++
  validCs 0 0 ++ validCs 1 1 ++
  [add .dx (.x 1) (.x 0)] ++ zeroTestCs .dx .zx .ex .t1 ++
  [add (.y 0) (.y 1) .sy] ++ zeroTestCs .sy .zy .ey .t2 ++
  [add (.y 0) (.y 0) .ty] ++ zeroTestCs .ty .zt .et .t3 ++
  [mul (.nι 0) (.ι 1) .s2, mul (.nι 0) (.nι 1) .c12, add .nzx .zx .one, add .nzy .zy .one,
   mul .c12 .zx .s3a, mul .s3a .zy .s3, mul .c12 .nzx .s4, mul .s3a .nzy .s5,
   add .dy (.y 1) (.y 0), mul .dy .ex .L4, mul .three (.x2 0) .tx, add .tx .ca .num,
   mul .num .et .L5, mul .s4 .L4 .q4, mul .s5 .L5 .q5, add .q4 .q5 .lam,
   mul .lam .lam .l2, add (.x 0) (.x 1) .sx, add .X3 .sx .l2, add .dX .X3 (.x 0),
   mul .lam .dX .mm, add .Y3 (.y 0) .mm, add .s4 .s5 .s45,
   mul (.ι 0) (.ι 1) .a1, mul .s2 (.ι 0) .a2, add .a1 .a2 .b1, add .b1 .s3 .mι,
   mul (.ι 0) (.x 1) .ux1, mul .s2 (.x 0) .ux2, mul .s45 .X3 .ux4, add .ux1 .ux2 .bx,
   add .bx .ux4 .mx,
   mul (.ι 0) (.y 1) .uy1, mul .s2 (.y 0) .uy2, mul .s45 .Y3 .uy4, add .uy1 .uy2 .by',
   add .by' .uy4 .my,
   add .mι .zero (.ι 2), add .mx .zero (.x 2), add .my .zero (.y 2)]

/-! ### Field semantics -/

variable {p : ℕ} [Fact p.Prime]

/-- A constraint holds for field values. -/
def HoldsF {V : Type} (v : V → ZMod p) : ModConstraint V → Prop
  | add i j k => v i + v j = v k
  | mul i j k => v i * v j = v k
  | const i c => v i = c

theorem holds_iff_holdsF {V : Type} (n : V → ℕ) (c : ModConstraint V) :
    c.Holds p n ↔ HoldsF (fun j ↦ (n j : ZMod p)) c := by
  cases c <;> simp only [Holds, HoldsF, ← Nat.cast_add, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff']

/-- `[a = 0]`. -/
def zt (a : ZMod p) : ZMod p := if a = 0 then 1 else 0

theorem zero_test {a z e w : ZMod p} (h₁ : a * z = 0) (h₂ : a * e = w) (h₃ : w + z = 1)
    (h₄ : z * e = 0) : z = zt a ∧ e = a⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    have hw : w = 0 := by rw [← h₂, zero_mul]
    have hz : z = 1 := by rw [← h₃, hw, zero_add]
    rw [hz, one_mul] at h₄
    simp [zt, hz, h₄]
  · have hz : z = 0 := (mul_eq_zero.1 h₁).resolve_left ha
    rw [hz, add_zero] at h₃
    exact ⟨by simp [zt, ha, hz], (eq_inv_of_mul_eq_one_right (h₂.trans h₃))⟩

theorem zt_spec (a : ZMod p) :
    a * zt a = 0 ∧ a * a⁻¹ + zt a = 1 ∧ zt a * a⁻¹ = 0 := by
  by_cases ha : a = 0 <;> simp [zt, ha]

section Values

variable (a : ZMod p) (r : Fin 3 → Fin 3 → ZMod p)

/-- `x₁ - x₂`. -/
def dxv : ZMod p := r 0 1 - r 1 1
/-- `y₁ + y₂`. -/
def syv : ZMod p := r 0 2 + r 1 2
/-- `2 y₁`. -/
def tyv : ZMod p := r 0 2 + r 0 2
/-- The selector of `P₂ = O ≠ P₁`. -/
def s2v : ZMod p := (1 - r 0 0) * r 1 0
/-- `[P₁ ≠ O ∧ P₂ ≠ O]`. -/
def c12v : ZMod p := (1 - r 0 0) * (1 - r 1 0)
/-- The selector of `P₂ = -P₁`. -/
def s3v : ZMod p := c12v r * zt (dxv r) * zt (syv r)
/-- The selector of the generic case. -/
def s4v : ZMod p := c12v r * (1 - zt (dxv r))
/-- The selector of doubling. -/
def s5v : ZMod p := c12v r * zt (dxv r) * (1 - zt (syv r))
/-- `3 x₁² + a`. -/
def numv : ZMod p := 3 * (r 0 1 * r 0 1) + a
/-- The slope `λ`. -/
def lamv : ZMod p :=
  s4v r * ((r 0 2 - r 1 2) * (dxv r)⁻¹) + s5v r * (numv a r * (tyv r)⁻¹)
/-- `λ² - x₁ - x₂`. -/
def X3v : ZMod p := lamv a r * lamv a r - (r 0 1 + r 1 1)
/-- `λ (x₁ - X₃) - y₁`. -/
def Y3v : ZMod p := lamv a r * (r 0 1 - X3v a r) - r 0 2

/-- The multiplexed flag `ι₃`. -/
def muxι : ZMod p := r 0 0 * r 1 0 + s2v r * r 0 0 + s3v r
/-- The multiplexed `x₃`. -/
def muxX : ZMod p := r 0 0 * r 1 1 + s2v r * r 0 1 + (s4v r + s5v r) * X3v a r
/-- The multiplexed `y₃`. -/
def muxY : ZMod p := r 0 0 * r 1 2 + s2v r * r 0 2 + (s4v r + s5v r) * Y3v a r

/-- The multiplexer computing the coordinates of `P₁ + P₂`. -/
def muxv : Fin 3 → ZMod p :=
  ![muxι r, muxX a r, muxY a r]

variable (b : ZMod p)

/-- The intended values of all variables, for interface coordinates `r t c`. -/
def ia : AV → ZMod p
  | .ι t => r t 0
  | .x t => r t 1
  | .y t => r t 2
  | .zero => 0
  | .one => 1
  | .three => 3
  | .ca => a
  | .cb => b
  | .nι t => 1 - r t.castSucc 0
  | .x2 t => r t.castSucc 1 * r t.castSucc 1
  | .x3 t => r t.castSucc 1 * r t.castSucc 1 * r t.castSucc 1
  | .y2 t => r t.castSucc 2 * r t.castSucc 2
  | .ax t => a * r t.castSucc 1
  | .r1 t => r t.castSucc 2 * r t.castSucc 2 - r t.castSucc 1 * r t.castSucc 1 * r t.castSucc 1
  | .r2 t => r t.castSucc 2 * r t.castSucc 2 - r t.castSucc 1 * r t.castSucc 1 * r t.castSucc 1 -
      a * r t.castSucc 1
  | .r3 t => r t.castSucc 2 * r t.castSucc 2 - r t.castSucc 1 * r t.castSucc 1 * r t.castSucc 1 -
      a * r t.castSucc 1 - b
  | .dx => dxv r
  | .zx => zt (dxv r)
  | .ex => (dxv r)⁻¹
  | .t1 => dxv r * (dxv r)⁻¹
  | .sy => syv r
  | .zy => zt (syv r)
  | .ey => (syv r)⁻¹
  | .t2 => syv r * (syv r)⁻¹
  | .ty => tyv r
  | .zt => zt (tyv r)
  | .et => (tyv r)⁻¹
  | .t3 => tyv r * (tyv r)⁻¹
  | .s2 => s2v r
  | .c12 => c12v r
  | .nzx => 1 - zt (dxv r)
  | .nzy => 1 - zt (syv r)
  | .s3a => c12v r * zt (dxv r)
  | .s3 => s3v r
  | .s4 => s4v r
  | .s5 => s5v r
  | .dy => r 0 2 - r 1 2
  | .L4 => (r 0 2 - r 1 2) * (dxv r)⁻¹
  | .tx => 3 * (r 0 1 * r 0 1)
  | .num => numv a r
  | .L5 => numv a r * (tyv r)⁻¹
  | .q4 => s4v r * ((r 0 2 - r 1 2) * (dxv r)⁻¹)
  | .q5 => s5v r * (numv a r * (tyv r)⁻¹)
  | .lam => lamv a r
  | .l2 => lamv a r * lamv a r
  | .sx => r 0 1 + r 1 1
  | .X3 => X3v a r
  | .dX => r 0 1 - X3v a r
  | .mm => lamv a r * (r 0 1 - X3v a r)
  | .Y3 => Y3v a r
  | .s45 => s4v r + s5v r
  | .a1 => r 0 0 * r 1 0
  | .a2 => s2v r * r 0 0
  | .b1 => r 0 0 * r 1 0 + s2v r * r 0 0
  | .mι => muxι r
  | .ux1 => r 0 0 * r 1 1
  | .ux2 => s2v r * r 0 1
  | .ux4 => (s4v r + s5v r) * X3v a r
  | .bx => r 0 0 * r 1 1 + s2v r * r 0 1
  | .mx => muxX a r
  | .uy1 => r 0 0 * r 1 2
  | .uy2 => s2v r * r 0 2
  | .uy4 => (s4v r + s5v r) * Y3v a r
  | .by' => r 0 0 * r 1 2 + s2v r * r 0 2
  | .my => muxY a r

/-- The validity conditions of point `t`. -/
def Valid (t : Fin 3) : Prop :=
  r t 0 * r t 0 = r t 0 ∧ r t 0 * r t 1 = 0 ∧ r t 0 * r t 2 = 0 ∧
    (1 - r t 0) * (r t 2 * r t 2 - r t 1 * r t 1 * r t 1 - a * r t 1 - b) = 0

end Values

/-- The interface coordinates of an assignment. -/
def coordsOf (v : AV → ZMod p) (t c : Fin 3) : ZMod p :=
  v (AV.pc t c)

variable {a₄ a₆ : ℕ} {v : AV → ZMod p}

theorem eq_ia_of_holdsF (h : ∀ c ∈ addCs a₄ a₆, HoldsF v c) :
    v = ia a₄ (coordsOf v) a₆ ∧ Valid a₄ (coordsOf v) a₆ 0 ∧ Valid a₄ (coordsOf v) a₆ 1 ∧
      coordsOf v 2 = muxv a₄ (coordsOf v) := by
  simp only [addCs, validCs, zeroTestCs, List.forall_mem_append, List.forall_mem_cons, HoldsF,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, and_assoc] at h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37,
    c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55,
    c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73,
    c74, c75, c76, c77, c78, c79, c80, c81, c82, c83⟩ := h
  have h_zero : v .zero = ia a₄ (coordsOf v) a₆ .zero := c0.trans Nat.cast_zero
  have h0 : v .zero = 0 := h_zero
  have h_one : v .one = ia a₄ (coordsOf v) a₆ .one := c1.trans Nat.cast_one
  have h1 : v .one = 1 := h_one
  have h_three : v .three = ia a₄ (coordsOf v) a₆ .three := c2.trans Nat.cast_ofNat
  have h_ca : v .ca = ia a₄ (coordsOf v) a₆ .ca := c3
  have h_cb : v .cb = ia a₄ (coordsOf v) a₆ .cb := c4
  have h_nι_0 : v (.nι 0) = ia a₄ (coordsOf v) a₆ (.nι 0) := by rw [eq_sub_of_add_eq c8, h_one]; rfl
  have h_x2_0 : v (.x2 0) = ia a₄ (coordsOf v) a₆ (.x2 0) := by rw [← c9]; rfl
  have h_x3_0 : v (.x3 0) = ia a₄ (coordsOf v) a₆ (.x3 0) := by rw [← c10, h_x2_0]; rfl
  have h_y2_0 : v (.y2 0) = ia a₄ (coordsOf v) a₆ (.y2 0) := by rw [← c11]; rfl
  have h_ax_0 : v (.ax 0) = ia a₄ (coordsOf v) a₆ (.ax 0) := by rw [← c12, h_ca]; rfl
  have h_r1_0 : v (.r1 0) = ia a₄ (coordsOf v) a₆ (.r1 0) := by
    rw [eq_sub_of_add_eq c13, h_y2_0, h_x3_0]
    rfl
  have h_r2_0 : v (.r2 0) = ia a₄ (coordsOf v) a₆ (.r2 0) := by
    rw [eq_sub_of_add_eq c14, h_r1_0, h_ax_0]
    rfl
  have h_r3_0 : v (.r3 0) = ia a₄ (coordsOf v) a₆ (.r3 0) := by
    rw [eq_sub_of_add_eq c15, h_r2_0, h_cb]
    rfl
  have h_nι_1 : v (.nι 1) = ia a₄ (coordsOf v) a₆ (.nι 1) := by
    rw [eq_sub_of_add_eq c20, h_one]
    rfl
  have h_x2_1 : v (.x2 1) = ia a₄ (coordsOf v) a₆ (.x2 1) := by rw [← c21]; rfl
  have h_x3_1 : v (.x3 1) = ia a₄ (coordsOf v) a₆ (.x3 1) := by rw [← c22, h_x2_1]; rfl
  have h_y2_1 : v (.y2 1) = ia a₄ (coordsOf v) a₆ (.y2 1) := by rw [← c23]; rfl
  have h_ax_1 : v (.ax 1) = ia a₄ (coordsOf v) a₆ (.ax 1) := by rw [← c24, h_ca]; rfl
  have h_r1_1 : v (.r1 1) = ia a₄ (coordsOf v) a₆ (.r1 1) := by
    rw [eq_sub_of_add_eq c25, h_y2_1, h_x3_1]
    rfl
  have h_r2_1 : v (.r2 1) = ia a₄ (coordsOf v) a₆ (.r2 1) := by
    rw [eq_sub_of_add_eq c26, h_r1_1, h_ax_1]
    rfl
  have h_r3_1 : v (.r3 1) = ia a₄ (coordsOf v) a₆ (.r3 1) := by
    rw [eq_sub_of_add_eq c27, h_r2_1, h_cb]
    rfl
  have h_dx : v .dx = ia a₄ (coordsOf v) a₆ .dx := by rw [eq_sub_of_add_eq c29]; rfl
  obtain ⟨hz33, he33⟩ := zero_test (c30.trans h0) c31 (c32.trans h1) (c33.trans h0)
  have h_zx : v .zx = ia a₄ (coordsOf v) a₆ .zx := by rw [hz33, h_dx]; rfl
  have h_ex : v .ex = ia a₄ (coordsOf v) a₆ .ex := by rw [he33, h_dx]; rfl
  have h_t1 : v .t1 = ia a₄ (coordsOf v) a₆ .t1 := by rw [← c31, h_dx, h_ex]; rfl
  have h_sy : v .sy = ia a₄ (coordsOf v) a₆ .sy := by rw [← c34]; rfl
  obtain ⟨hz38, he38⟩ := zero_test (c35.trans h0) c36 (c37.trans h1) (c38.trans h0)
  have h_zy : v .zy = ia a₄ (coordsOf v) a₆ .zy := by rw [hz38, h_sy]; rfl
  have h_ey : v .ey = ia a₄ (coordsOf v) a₆ .ey := by rw [he38, h_sy]; rfl
  have h_t2 : v .t2 = ia a₄ (coordsOf v) a₆ .t2 := by rw [← c36, h_sy, h_ey]; rfl
  have h_ty : v .ty = ia a₄ (coordsOf v) a₆ .ty := by rw [← c39]; rfl
  obtain ⟨hz43, he43⟩ := zero_test (c40.trans h0) c41 (c42.trans h1) (c43.trans h0)
  have h_zt : v .zt = ia a₄ (coordsOf v) a₆ .zt := by rw [hz43, h_ty]; rfl
  have h_et : v .et = ia a₄ (coordsOf v) a₆ .et := by rw [he43, h_ty]; rfl
  have h_t3 : v .t3 = ia a₄ (coordsOf v) a₆ .t3 := by rw [← c41, h_ty, h_et]; rfl
  have h_s2 : v .s2 = ia a₄ (coordsOf v) a₆ .s2 := by rw [← c44, h_nι_0]; rfl
  have h_c12 : v .c12 = ia a₄ (coordsOf v) a₆ .c12 := by rw [← c45, h_nι_0, h_nι_1]; rfl
  have h_nzx : v .nzx = ia a₄ (coordsOf v) a₆ .nzx := by rw [eq_sub_of_add_eq c46, h_one, h_zx]; rfl
  have h_nzy : v .nzy = ia a₄ (coordsOf v) a₆ .nzy := by rw [eq_sub_of_add_eq c47, h_one, h_zy]; rfl
  have h_s3a : v .s3a = ia a₄ (coordsOf v) a₆ .s3a := by rw [← c48, h_c12, h_zx]; rfl
  have h_s3 : v .s3 = ia a₄ (coordsOf v) a₆ .s3 := by rw [← c49, h_s3a, h_zy]; rfl
  have h_s4 : v .s4 = ia a₄ (coordsOf v) a₆ .s4 := by rw [← c50, h_c12, h_nzx]; rfl
  have h_s5 : v .s5 = ia a₄ (coordsOf v) a₆ .s5 := by rw [← c51, h_s3a, h_nzy]; rfl
  have h_dy : v .dy = ia a₄ (coordsOf v) a₆ .dy := by rw [eq_sub_of_add_eq c52]; rfl
  have h_L4 : v .L4 = ia a₄ (coordsOf v) a₆ .L4 := by rw [← c53, h_dy, h_ex]; rfl
  have h_tx : v .tx = ia a₄ (coordsOf v) a₆ .tx := by rw [← c54, h_three, h_x2_0]; rfl
  have h_num : v .num = ia a₄ (coordsOf v) a₆ .num := by rw [← c55, h_tx, h_ca]; rfl
  have h_L5 : v .L5 = ia a₄ (coordsOf v) a₆ .L5 := by rw [← c56, h_num, h_et]; rfl
  have h_q4 : v .q4 = ia a₄ (coordsOf v) a₆ .q4 := by rw [← c57, h_s4, h_L4]; rfl
  have h_q5 : v .q5 = ia a₄ (coordsOf v) a₆ .q5 := by rw [← c58, h_s5, h_L5]; rfl
  have h_lam : v .lam = ia a₄ (coordsOf v) a₆ .lam := by rw [← c59, h_q4, h_q5]; rfl
  have h_l2 : v .l2 = ia a₄ (coordsOf v) a₆ .l2 := by rw [← c60, h_lam]; rfl
  have h_sx : v .sx = ia a₄ (coordsOf v) a₆ .sx := by rw [← c61]; rfl
  have h_X3 : v .X3 = ia a₄ (coordsOf v) a₆ .X3 := by rw [eq_sub_of_add_eq c62, h_l2, h_sx]; rfl
  have h_dX : v .dX = ia a₄ (coordsOf v) a₆ .dX := by rw [eq_sub_of_add_eq c63, h_X3]; rfl
  have h_mm : v .mm = ia a₄ (coordsOf v) a₆ .mm := by rw [← c64, h_lam, h_dX]; rfl
  have h_Y3 : v .Y3 = ia a₄ (coordsOf v) a₆ .Y3 := by rw [eq_sub_of_add_eq c65, h_mm]; rfl
  have h_s45 : v .s45 = ia a₄ (coordsOf v) a₆ .s45 := by rw [← c66, h_s4, h_s5]; rfl
  have h_a1 : v .a1 = ia a₄ (coordsOf v) a₆ .a1 := by rw [← c67]; rfl
  have h_a2 : v .a2 = ia a₄ (coordsOf v) a₆ .a2 := by rw [← c68, h_s2]; rfl
  have h_b1 : v .b1 = ia a₄ (coordsOf v) a₆ .b1 := by rw [← c69, h_a1, h_a2]; rfl
  have h_mι : v .mι = ia a₄ (coordsOf v) a₆ .mι := by rw [← c70, h_b1, h_s3]; rfl
  have h_ux1 : v .ux1 = ia a₄ (coordsOf v) a₆ .ux1 := by rw [← c71]; rfl
  have h_ux2 : v .ux2 = ia a₄ (coordsOf v) a₆ .ux2 := by rw [← c72, h_s2]; rfl
  have h_ux4 : v .ux4 = ia a₄ (coordsOf v) a₆ .ux4 := by rw [← c73, h_s45, h_X3]; rfl
  have h_bx : v .bx = ia a₄ (coordsOf v) a₆ .bx := by rw [← c74, h_ux1, h_ux2]; rfl
  have h_mx : v .mx = ia a₄ (coordsOf v) a₆ .mx := by rw [← c75, h_bx, h_ux4]; rfl
  have h_uy1 : v .uy1 = ia a₄ (coordsOf v) a₆ .uy1 := by rw [← c76]; rfl
  have h_uy2 : v .uy2 = ia a₄ (coordsOf v) a₆ .uy2 := by rw [← c77, h_s2]; rfl
  have h_uy4 : v .uy4 = ia a₄ (coordsOf v) a₆ .uy4 := by rw [← c78, h_s45, h_Y3]; rfl
  have h_byq : v .by' = ia a₄ (coordsOf v) a₆ .by' := by rw [← c79, h_uy1, h_uy2]; rfl
  have h_my : v .my = ia a₄ (coordsOf v) a₆ .my := by rw [← c80, h_byq, h_uy4]; rfl
  refine ⟨?_,
    ⟨c5, c6.trans h0, c7.trans h0, by have h := c16; rw [h_nι_0, h_r3_0, h0] at h; exact h⟩,
    ⟨c17, c18.trans h0, c19.trans h0, by have h := c28; rw [h_nι_1, h_r3_1, h0] at h; exact h⟩,
    ?_⟩
  · funext X
    cases X <;> first | rfl | assumption | (rename_i t; fin_cases t <;> assumption)
  · funext c
    fin_cases c
    · have h := c81
      rw [h_mι, h0, add_zero] at h
      exact h.symm
    · have h := c82
      rw [h_mx, h0, add_zero] at h
      exact h.symm
    · have h := c83
      rw [h_my, h0, add_zero] at h
      exact h.symm

theorem holdsF_ia {r : Fin 3 → Fin 3 → ZMod p} (h0 : Valid a₄ r a₆ 0) (h1 : Valid a₄ r a₆ 1)
    (hm : r 2 = muxv a₄ r) : ∀ c ∈ addCs a₄ a₆, HoldsF (ia a₄ r a₆) c := by
  simp only [addCs, validCs, zeroTestCs, List.forall_mem_append, List.forall_mem_cons, HoldsF,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, and_assoc]
  obtain ⟨h01, h02, h03, h04⟩ := h0
  obtain ⟨h11, h12, h13, h14⟩ := h1
  repeat' apply And.intro
  all_goals first
    | rfl | exact Nat.cast_zero.symm | exact Nat.cast_one.symm | exact Nat.cast_ofNat.symm
    | assumption | exact (zt_spec _).1 | exact (zt_spec _).2.1 | exact (zt_spec _).2.2
    | (simp only [ia, add_zero]; rw [hm]; rfl)
    | (simp only [ia, dxv, X3v, Y3v, Fin.castSucc_zero, show Fin.castSucc (1 : Fin 2) = 1 from rfl]
       ring)

/-- **The solutions of the point-addition system** are the intended values, for coordinates of
two valid points and their multiplexed sum. -/
theorem sys_iff :
    (∀ c ∈ addCs a₄ a₆, HoldsF v c) ↔
      v = ia a₄ (coordsOf v) a₆ ∧ Valid a₄ (coordsOf v) a₆ 0 ∧ Valid a₄ (coordsOf v) a₆ 1 ∧
        coordsOf v 2 = muxv a₄ (coordsOf v) := by
  refine ⟨eq_ia_of_holdsF, fun ⟨hv, h0, h1, hm⟩ ↦ ?_⟩
  rw [hv]
  exact holdsF_ia h0 h1 hm

end EC

end ECDLog

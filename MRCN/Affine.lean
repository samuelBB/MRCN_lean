import MRCN.Base

set_option autoImplicit false
namespace MRCN
namespace Obstruction

/-- Signed vertical residual after choosing the direction from M to P. -/
def Resid (m b x y : ℝ) := y - (m*x + b)

/-- A common affine change of coordinates for *all* lines. Parallel lines
are allowed. Each row is rescaled by its own strictly positive factor. -/
theorem verticalize {P M : Pt} (hne : P ≠ M) :
    ∃ X Y : Pt → ℝ, ∀ f : Form, f.val M < 0 → 0 < f.val P →
      ∃ m b : ℝ, ∀ z : Pt, f.val z = (f.val P - f.val M) * Resid m b (X z) (Y z) := by
  by_cases hx : P.1 = M.1
  · have hy : P.2 - M.2 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Prod.ext hx h))
    let Y := fun z : Pt => (z.2-M.2)/(P.2-M.2)
    let X := fun z : Pt => (z.1-M.1) - Y z * (P.1-M.1)
    refine ⟨X,Y,?_⟩
    intro f hM hP
    have hd : f.val P - f.val M ≠ 0 := by linarith
    refine ⟨-f.a/(f.val P - f.val M), -f.val M/(f.val P - f.val M),?_⟩
    intro z
    unfold Resid
    field_simp
    dsimp [Form.val, X, Y]
    field_simp
    ring
  · have hy : P.1-M.1 ≠ 0 := sub_ne_zero.mpr hx
    let Y := fun z : Pt => (z.1-M.1)/(P.1-M.1)
    let X := fun z : Pt => (z.2-M.2) - Y z * (P.2-M.2)
    refine ⟨X,Y,?_⟩
    intro f hM hP
    have hd : f.val P - f.val M ≠ 0 := by linarith
    refine ⟨-f.b/(f.val P - f.val M), -f.val M/(f.val P - f.val M),?_⟩
    intro z
    unfold Resid
    field_simp
    dsimp [Form.val, X, Y]
    field_simp
    ring

theorem fromPos {m b x y d z : ℝ} (hd : 0 < d) (hz : z = d * Resid m b x y)
    (s : 0 < z) : m*x + b < y := by
  rw [hz] at s
  exact sub_pos.mp (pos_of_mul_pos_right s hd.le)

theorem fromNeg {m b x y d z : ℝ} (hd : 0 < d) (hz : z = d * Resid m b x y)
    (s : z < 0) : y < m*x + b := by
  by_contra! h
  rw [hz] at s
  exact (not_lt_of_ge (mul_nonneg hd.le (sub_nonneg.mpr h))) s

/-- Two witness abscissae straddling an intersection. -/
theorem reverse_gap {i j b c x y : ℝ}
    (hx : i*x + b < j*x + c) (hy : j*y + c < i*y + b) :
    0 < (j-i)*(x-y) := by nlinarith only [hx,hy]

theorem rise {i j b c x y : ℝ} (h : i ≤ j)
    (hx : i*x + b < j*x + c) (hy : j*y + c < i*y + b) :
    i < j ∧ y < x := by
  have h1 := reverse_gap hx hy
  have h2 := pos_of_mul_pos_right h1 (sub_nonneg.mpr h)
  exact ⟨sub_pos.mp (pos_of_mul_pos_left h1 h2.le), sub_pos.mp h2⟩

theorem compareSlope {i j b c x y : ℝ} (h : y < x)
    (hx : i*x + b < j*x + c) (hy : j*y + c < i*y + b) : i < j :=
  sub_pos.mp (pos_of_mul_pos_left (reverse_gap hx hy) (sub_nonneg.mpr h.le))

abbrev Vec := ℕ → ℝ
noncomputable def Xij (m b : Vec) (i j : ℕ) := (b i - b j) / (m j - m i)
def D (m b : Vec) (i j k : ℕ) :=
  (m j - m i)*(b j - b k) - (m k - m j)*(b i - b j)

variable {m b : Vec} {i j k : ℕ}
theorem crossed {x : ℝ} (h : m i < m j)
    (he : m i*x+b i < m j*x+b j) : Xij m b i j < x := by
  apply (div_lt_iff₀ (sub_pos.mpr h)).2
  nlinarith only [he]

theorem before {x : ℝ} (h : m i < m j)
    (he : m j*x+b j < m i*x+b i) : x < Xij m b i j := by
  apply (lt_div_iff₀ (sub_pos.mpr h)).2
  nlinarith only [he]

theorem three (h : m i < m j) (g : m j < m k) :
    (Xij m b i j < Xij m b j k ↔ 0 < D m b i j k) ∧
    (Xij m b i j < Xij m b i k ↔ 0 < D m b i j k) ∧
    (Xij m b i k < Xij m b j k ↔ 0 < D m b i j k) ∧
    (Xij m b j k < Xij m b i j ↔ 0 < -D m b i j k) ∧
    (Xij m b i k < Xij m b i j ↔ 0 < -D m b i j k) ∧
    (Xij m b j k < Xij m b i k ↔ 0 < -D m b i j k) := by
  have h₁ := sub_pos.mpr h
  have h₂ := sub_pos.mpr g
  have h₃ := sub_pos.mpr (lt_trans h g)
  unfold Xij D
  simp only [div_lt_div_iff₀ h₁ h₂, div_lt_div_iff₀ h₁ h₃, div_lt_div_iff₀ h₃ h₂,
    div_lt_div_iff₀ h₂ h₁, div_lt_div_iff₀ h₃ h₁, div_lt_div_iff₀ h₂ h₃]
  repeat' first | constructor | (intro e; linarith only [e])

theorem gm {a b c d : ℝ} (h : b < a) (p : 0 < b) (g : d < c) (q : 0 < d) :
    b*d < a*c := mul_lt_mul h g.le q (lt_trans p h).le |>.trans_le (le_refl _)
end Obstruction
end MRCN

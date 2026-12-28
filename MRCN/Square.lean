import MRCN.Base
set_option autoImplicit false
noncomputable section
namespace MRCN.Projective
abbrev H := ℝ × ℝ × ℝ
def cross (u v : H) : H :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def gate (a b c d : H) := cross (cross a b) (cross c d)
def O : H := (0,0,1)
def I : H := (1,0,0)
def Q : H := (0,1,0)
def A : H := (1,1,1)
def P (x : ℝ) : H := (x,0,1)
def Y (x : ℝ) := gate O A (P x) Q
def Z (x : ℝ) := gate (P x) A I Q

/-- Signs of homogeneous representatives are immaterial. -/
theorem frame :
    gate A Q O I = (-1,0,-1) ∧
    gate O A I Q = (1,1,0) ∧
    gate (P 1) (1,1,0) A I = (-2,-1,-1) ∧
    gate (2,1,1) Q O I = (-2,0,-1) := by
  norm_num [gate,cross,A,Q,I,O,P]

theorem square (x : ℝ) :
    Y x = (x,x,1) ∧ Z x = (1-x,1,0) ∧
    gate (Y x) (Z x) O I = (-(x^2),0,-1) := by
  simp [Y,Z,P,A,Q,I,O,gate,cross]
  ring

def bracket (a b c : H) : ℝ :=
  (cross a b).1*c.1+(cross a b).2.1*c.2.1+(cross a b).2.2*c.2.2
def generic (a b c d : H) :=
  bracket a b c ≠ 0 ∧ bracket a b d ≠ 0 ∧ bracket a c d ≠ 0 ∧ bracket b c d ≠ 0

theorem admissible (x : ℝ) (hx : 2 < x) :
    generic O A (P x) Q ∧ generic (P x) A I Q ∧ generic (Y x) (Z x) O I := by
  rw [(square x).1,(square x).2.1]
  simp [generic,bracket,P,A,Q,I,O,cross]
  repeat' constructor
  all_goals nlinarith [sq_nonneg (x-1)]

def axis (o p i x : ℝ) := ((x-o)/(i-x))*((i-p)/(p-o))
theorem axis_strict {o p i x y : ℝ} (op : o < p) (pi' : p < i)
    (xy : x < y) (yi : y < i) : axis o p i x < axis o p i y := by
  apply mul_lt_mul_of_pos_right _ (div_pos (sub_pos.mpr pi') (sub_pos.mpr op))
  rw [div_lt_div_iff₀ (sub_pos.mpr (xy.trans yi)) (sub_pos.mpr yi)]
  linarith [mul_pos (sub_pos.mpr xy) (sub_pos.mpr (op.trans pi'))]
end MRCN.Projective

import MRCN.Protect
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Model
open Cells
/-- Affine chart with denominator x+y+z. -/
def O : Pt := (0,0)
def I : Pt := (1,0)
def A : Pt := (1/3,1/3)
def Q : Pt := (0,1)
def P : Pt := (1/2,0)
def J : Pt := (1/2,1/2)
def T : Pt := (1/2,1/4)
def D : Pt := (2/3,0)
def V (x : ℝ) : Pt := (x/(x+1),0)
def Y (x : ℝ) : Pt := (x/(2*x+1),x/(2*x+1))
def Z (x : ℝ) : Pt := ((1-x)/(2-x),1/(2-x))

theorem meet {a b c d p : Pt} (u : det a b p = 0) (v : det c d p = 0)
    (e : det a b c ≠ 0) (f : det a b d ≠ 0) (g : det c d a ≠ 0) (k : det c d b ≠ 0) :
    Crossing a b c d p := by
  refine ⟨?_,?_,u,v,e,f,g,k⟩
  · rintro rfl;exact e (by rw [det_rotate,det_self])
  · rintro rfl;exact g (by rw [det_rotate,det_self])

theorem pGate : Crossing A Q O I P := by
  apply meet <;> norm_num [det,join,Form.val,A,Q,O,I,P]

theorem jGate : Crossing O A I Q J := by
  apply meet <;> norm_num [det,join,Form.val,O,A,I,Q,J]

theorem tGate : Crossing P J A I T := by
  apply meet <;> norm_num [det,join,Form.val,P,J,A,I,T]

theorem twoGate : Crossing T Q O I D := by
  apply meet <;> norm_num [det,join,Form.val,T,Q,O,I,D]

theorem lift {x : ℝ} (h : 2 < x) : Crossing O A (V x) Q (Y x) := by
  have hx : 0 < x := by linarith
  have ne : 2-x ≠ 0 := sub_ne_zero.mpr h.ne
  apply meet <;> norm_num [det,join,Form.val,O,A,V,Q,I,Y,Z] <;>
    (try field_simp) <;> first | ring1 | (try constructor) <;> nlinarith [sq_pos_of_pos hx]

theorem direction {x : ℝ} (h : 2 < x) : Crossing (V x) A I Q (Z x) := by
  have hx : 0 < x := by linarith
  have ne : 2-x ≠ 0 := sub_ne_zero.mpr h.ne
  apply meet <;> norm_num [det,join,Form.val,O,A,V,Q,I,Y,Z] <;>
    (try field_simp) <;> first | ring1 | nlinarith [sq_pos_of_pos hx]

theorem result {x : ℝ} (h : 2 < x) : Crossing (Y x) (Z x) O I (V (x^2)) := by
  have hx : 0 < x := by linarith
  have ne : 2-x ≠ 0 := sub_ne_zero.mpr h.ne
  apply meet <;> norm_num [det,join,Form.val,O,A,V,Q,I,Y,Z] <;>
    (try field_simp) <;> first | ring1 | (try constructor) <;> nlinarith [sq_pos_of_pos hx]
end MRCN.Model

import MRCN.Joins
import MRCN.Square
set_option autoImplicit false
noncomputable section
namespace MRCN.Cells
open Gate
variable {a b p : Pt}

theorem propagate (ne : a ≠ b) (eq : det a b p = 0)
    (X Y W : Form) (r s : ℝ)
    (ha : X.val a = r*Y.val a + s*W.val a)
    (hb : X.val b = r*Y.val b + s*W.val b) :
    X.val p = r*Y.val p + s*W.val p := by
  obtain ⟨t,rfl⟩ := along ne eq
  simp only [affine]
  linear_combination (1-t)*ha + t*hb

structure Chart (O I Q A : Pt) where
  X : Form
  Y : Form
  W : Form
  xo : X.val O = 0
  xq : X.val Q = 0
  xa : X.val A = 1
  yo : Y.val O = 0
  yi : Y.val I = 0
  ya : Y.val A = 1
  wi : W.val I = 0
  wq : W.val Q = 0
  wa : W.val A = 1
  wo : W.val O ≠ 0

variable {O I Q A P J T D : Pt}
def normalized (a b c : Pt) := scale (det a b c)⁻¹ (join a b)
theorem eval_norm (a b c p : Pt) : (normalized a b c).val p = (det a b c)⁻¹ * det a b p :=
  scaled _ _ _

/-- The first recovered gate supplies all four nonvanishing minors. -/
def chart (h : Crossing A Q O I P) : Chart O I Q A where
  X := normalized Q O A
  Y := normalized O I A
  W := normalized I Q A
  xo := by simp [eval_norm]
  xq := by simp [eval_norm]
  xa := by rw [eval_norm,inv_mul_cancel₀ (by rw [← det_rotate];exact h.abc)]
  yo := by simp [eval_norm]
  yi := by simp [eval_norm]
  ya := by rw [eval_norm,inv_mul_cancel₀ h.cda]
  wi := by simp [eval_norm]
  wq := by simp [eval_norm]
  wa := by
    rw [eval_norm,inv_mul_cancel₀]
    rw [det_swap,← det_rotate];exact neg_ne_zero.mpr h.abd
  wo := by
    rw [eval_norm]
    exact mul_ne_zero (inv_ne_zero (by rw [det_swap,← det_rotate];exact neg_ne_zero.mpr h.abd))
      (by rw [← det_rotate];exact h.cdb)

variable (C : Chart O I Q A)

theorem one_coord (h : Crossing A Q O I P) (K : Chart O I Q A) :
    K.X.val P = K.W.val P := by
  simpa using propagate h.ab h.left K.X K.Y K.W 0 1
    (by rw [K.xa,K.wa];ring) (by rw [K.xq,K.wq];ring)

theorem axis_zero (h : Crossing A Q O I P) (K : Chart O I Q A) : K.Y.val P = 0 := by
  obtain ⟨t,rfl⟩ := along h.cd h.right
  simp [affine,K.yo,K.yi]

theorem double_coord (K : Chart O I Q A) (h : Crossing A Q O I P)
    (j : Crossing O A I Q J) (t : Crossing P J A I T) (d : Crossing T Q O I D) :
    K.X.val D = 2*K.W.val D := by
  have xj : K.X.val J = K.Y.val J := by
    simpa using propagate j.ab j.left K.X K.Y K.W 1 0
      (by rw [K.xo,K.yo];ring) (by rw [K.xa,K.ya];ring)
  have wj : K.W.val J = 0 := by
    obtain ⟨s,rfl⟩ := along j.cd j.right
    simp [affine,K.wi,K.wq]
  have xt := propagate t.ab t.left K.X K.Y K.W 1 1
    (by rw [one_coord h K,axis_zero h K];ring) (by rw [xj,wj];ring)
  have yt := propagate t.cd t.right K.Y K.X K.W 0 1
    (by rw [K.ya,K.wa];ring) (by rw [K.yi,K.wi];ring)
  simpa using propagate d.ab d.left K.X K.Y K.W 0 2
    (by linarith only [xt,yt]) (by rw [K.xq,K.wq];ring)

theorem square_coord (K : Chart O I Q A) {V Y Z S : Pt} (k : ℝ)
    (xv : K.X.val V = k*K.W.val V) (yv : K.Y.val V = 0)
    (y : Crossing O A V Q Y) (z : Crossing V A I Q Z)
    (s : Crossing Y Z O I S) : K.X.val S = k^2*K.W.val S := by
  have y1 := propagate y.ab y.left K.X K.Y K.W 1 0
    (by rw [K.xo,K.yo];ring) (by rw [K.xa,K.ya];ring)
  have y2 := propagate y.cd y.right K.X K.Y K.W 0 k
    (by rw [xv];ring) (by rw [K.xq,K.wq];ring)
  have z1 := propagate z.ab z.left K.X K.Y K.W (1-k) k
    (by rw [xv,yv];ring) (by rw [K.xa,K.ya,K.wa];ring)
  have z2 : K.W.val Z = 0 := by
    obtain ⟨t,rfl⟩ := along z.cd z.right
    simp [affine,K.wi,K.wq]
  have ys : K.Y.val S = 0 := by
    obtain ⟨t,rfl⟩ := along s.cd s.right
    simp [affine,K.yo,K.yi]
  have h := propagate s.ab s.left K.X K.Y K.W (1-k) (k^2)
    (by linear_combination (1-k)*y1 + k*y2) (by rw [z2] at z1 ⊢; linarith only [z1])
  simpa [ys] using h
end MRCN.Cells

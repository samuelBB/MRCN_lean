import MRCN.SweepOrder
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Fold
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}

variable [Fintype X] (r : X → ℕ) (b : X → Bool)
def key (x : X) := if b x then 2*(∑ z, r z)+1-r x else r x

theorem limit (x : X) : r x ≤ ∑ z, r z :=
  single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem key_inj (h : Function.Injective r) : Function.Injective (key r b) := by
  intro x y a
  have := limit r x
  have := limit r y
  apply h
  unfold key at a
  split_ifs at a <;> omega

def sign (v : Bool) (t : ℝ) := if v then t < 0 else 0 < t

theorem middle {d : X → Pt} (g : curve (key r b) d) {x y z : X}
    (a : r x < r y) (c : r y < r z) : sign (b y) (det (d x) (d y) (d z)) := by
  have := limit r x
  have := limit r y
  have := limit r z
  have h := det_swap (d x) (d y) (d z)
  have j := det_rotate (d x) (d y) (d z)
  have k := det_rotate (d y) (d z) (d x)
  have m := det_rotate (d y) (d x) (d z)
  have n := det_rotate (d x) (d z) (d y)
  cases ex : b x <;> cases ey : b y <;> cases ez : b z <;> simp only [sign,Bool.false_eq_true,if_false,if_true]
  · have u := g x y z (by simp only [key,ex,ey,Bool.false_eq_true,if_false];omega) (by simp only [key,ey,ez,Bool.false_eq_true,if_false];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g x y z (by simp only [key,ex,ey,Bool.false_eq_true,if_false];omega) (by simp only [key,ey,ez,Bool.false_eq_true,if_false,if_true];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g x z y (by simp only [key,ex,ez,Bool.false_eq_true,if_false];omega) (by simp only [key,ez,ey,Bool.false_eq_true,if_false,if_true];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g x z y (by simp only [key,ex,ez,Bool.false_eq_true,if_false,if_true];omega) (by simp only [key,ez,ey,if_true];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g y z x (by simp only [key,ey,ez,Bool.false_eq_true,if_false];omega) (by simp only [key,ez,ex,Bool.false_eq_true,if_false,if_true];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g y z x (by simp only [key,ey,ez,Bool.false_eq_true,if_false,if_true];omega) (by simp only [key,ez,ex,if_true];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g z y x (by simp only [key,ez,ey,Bool.false_eq_true,if_false,if_true];omega) (by simp only [key,ey,ex,if_true];omega)
    linarith only [u,h,j,k,m,n]
  · have u := g z y x (by simp only [key,ez,ey,if_true];omega) (by simp only [key,ey,ex,if_true];omega)
    linarith only [u,h,j,k,m,n]

theorem middle_pairs {d : X → Pt} (g : curve (key r b) d) {x y z w : X}
    (a : r x < r y) (c : r y < r z) (e : r z < r w) :
    (b y = b z → geom d (x,z) (y,w)) ∧ (b y ≠ b z → geom d (x,w) (y,z)) := by
  have h₁ := middle r b g a c
  have h₂ := middle r b g a (c.trans e)
  have h₃ := middle r b g (a.trans c) e
  have h₄ := middle r b g c e
  have sw (u v t : Pt) : det u t v = -det u v t := by
    rw [det_rotate,det_swap,← det_rotate]
  simp only [geom,Cross,sw (d x) (d y) (d z),sw (d y) (d z) (d w),
    sw (d x) (d y) (d w),sw (d x) (d z) (d w),
    ← det_rotate (d x) (d y) (d w),← det_rotate (d x) (d y) (d z)]
  cases f : b y <;> cases t : b z <;> simp [sign,f,t] at h₁ h₂ h₃ h₄ ⊢ <;>
    constructor <;> first | exact mul_neg_of_neg_of_pos (neg_neg_of_pos h₁) h₃ |
    exact mul_neg_of_pos_of_neg (neg_pos.mpr h₁) h₃ | nlinarith
end MRCN.Split.Fold

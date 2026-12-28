import MRCN.Concentration
import Mathlib.Data.Fintype.Perm
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Fold
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}

theorem cr_rev (a b c d : Pt) : cr a b c d = cr a b d c :=
  congrArg mark (propext ⟨fun h => reverse h,fun h => reverse h⟩)

theorem cr_left (a b c d : Pt) : cr a b c d = cr b a c d := by
  rw [cr_swap,cr_rev,cr_swap]

def tri (a b c d : Pt) := cr a b c d + cr a c b d + cr a d b c
theorem tri_flip (a b c d : Pt) : tri a b c d = tri b a c d := by
  unfold tri
  rw [cr_left a b,cr_swap a c,cr_swap a d]
  ring
theorem tri_mid (a b c d : Pt) : tri a b c d = tri a c b d := by
  unfold tri
  rw [cr_rev a d];ring
theorem tri_end (a b c d : Pt) : tri a b c d = tri a b d c := by
  unfold tri
  rw [cr_rev a b];ring

variable {d : X → Pt} {r : X → ℕ} {x y z w : X}

theorem sorted (g : curve r d) (a : r x < r y) (b : r y < r z) (c : r z < r w) :
    1 ≤ tri (d x) (d y) (d z) (d w) := by
  unfold tri cr
  rw [show mark (Cross (d x) (d z) (d y) (d w)) = 1 from if_pos (curve_cross g a b c)]
  exact le_trans (le_add_of_nonneg_left (mark_nn _)) (le_add_of_nonneg_right (mark_nn _))

theorem order_last (g : curve r d) (a : r x < r y) (b : r y < r z)
    (c : r y < r w) (n : r z ≠ r w) : 1 ≤ tri (d x) (d y) (d z) (d w) := by
  rcases lt_or_gt_of_ne n with h|h
  · exact sorted g a b h
  · rw [tri_end];exact sorted g a c h

theorem order_three (g : curve r d) (a : r x < r y) (b : r x < r z)
    (c : r x < r w) (p : r y ≠ r z) (q : r y ≠ r w) (s : r z ≠ r w) :
    1 ≤ tri (d x) (d y) (d z) (d w) := by
  rcases (show r y < r z ∧ r y < r w ∨ r z < r y ∧ r z < r w ∨ r w < r y ∧ r w < r z by omega)
    with h|h|h
  · exact order_last g a h.1 h.2 s
  · rw [tri_mid];exact order_last g b h.1 h.2 q
  · rw [tri_end,tri_mid];exact order_last g c h.1 h.2 p

theorem four_points (g : curve r d) (inj : Function.Injective r)
    (a : x ≠ y) (b : z ≠ w) (e : separate (x,y) (z,w)) :
    1 ≤ tri (d x) (d y) (d z) (d w) := by
  have u : r x ≠ r z := inj.ne e.1
  have v : r x ≠ r w := inj.ne e.2.1
  have t : r y ≠ r z := inj.ne e.2.2.1
  have k : r y ≠ r w := inj.ne e.2.2.2
  have l := inj.ne a
  have m := inj.ne b
  rcases (show (r x < r y ∧ r x < r z ∧ r x < r w) ∨ (r y < r x ∧ r y < r z ∧ r y < r w) ∨
    (r z < r x ∧ r z < r y ∧ r z < r w) ∨ (r w < r x ∧ r w < r y ∧ r w < r z) by omega)
    with h|h|h|h
  · exact order_three g h.1 h.2.1 h.2.2 t k m
  · rw [tri_flip];exact order_three g h.1 h.2.1 h.2.2 u v m
  · rw [tri_mid,tri_flip];exact order_three g h.1 h.2.1 h.2.2 l v k
  · rw [tri_end,tri_mid,tri_flip];exact order_three g h.1 h.2.1 h.2.2 l u t
end MRCN.Split.Fold

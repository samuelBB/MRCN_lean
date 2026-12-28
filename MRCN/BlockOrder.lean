import MRCN.UniformThird
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.Block
open Finset Fold
open scoped Classical
variable {X I : Type} [Fintype X] {k : ℕ} (c : X → Fin k)

/-- A single random permutation gives the order inside each color. -/
def slot (σ : Equiv.Perm X) (x : X) := (c x).val * Fintype.card X + rank (σ x)
def draw (σ : Equiv.Perm X) := parabola (slot c σ)

theorem earlier (σ : Equiv.Perm X) {x y} (h : c x < c y) :
    slot c σ x < slot c σ y := by
  have t := Nat.mul_le_mul_right (Fintype.card X) (show (c x).val+1 ≤ (c y).val from h)
  rw [Nat.succ_mul] at t
  unfold slot
  have := rank_lt (σ x)
  omega

theorem distinct (σ : Equiv.Perm X) : Function.Injective (slot c σ) := by
  intro x y e
  rcases lt_trichotomy (c x) (c y) with h|h|h
  · exact ((earlier c σ h).ne e).elim
  · unfold slot at e
    rw [h] at e
    exact σ.injective (rank_inj (Nat.add_left_cancel e))
  · exact ((earlier c σ h).ne e.symm).elim

theorem outside (σ : Equiv.Perm X) {x y z} (h : c x = c y) (a : c x ≠ c z)
    (b : slot c σ x < slot c σ y) :
    0 < det (draw c σ x) (draw c σ y) (draw c σ z) := by
  rcases lt_or_gt_of_ne a with u|u
  · exact parabolic _ _ _ _ b (earlier c σ (h ▸ u : c y < c z))
  · rw [← det_rotate];exact parabolic _ _ _ _ (earlier c σ u) b

def mass (x y z w : X) := ∑ σ : Equiv.Perm X,
  cr (draw c σ x) (draw c σ y) (draw c σ z) (draw c σ w)

variable {x y z w : X}
theorem zero (a : x ≠ y) (h : c x = c y) (t : c x ≠ c z) (u : c x ≠ c w) :
    mass c x y z w = 0 := by
  apply sum_eq_zero
  intro σ _
  apply if_neg
  intro r
  rcases lt_or_gt_of_ne ((distinct c σ).ne a) with b|b
  · exact (mul_pos (outside c σ h t b) (outside c σ h u b)).not_gt r.1
  · have m := mul_pos (outside c σ h.symm (h ▸ t) b) (outside c σ h.symm (h ▸ u) b)
    rw [det_swap,det_swap (draw c σ y) (draw c σ x) (draw c σ w),neg_mul_neg] at m
    exact m.not_gt r.1

theorem flip (x y z w : X) : mass c x y z w = mass c y x z w :=
  sum_congr rfl fun _ _ => cr_left _ _ _ _
theorem rev (x y z w : X) : mass c x y z w = mass c x y w z :=
  sum_congr rfl fun _ _ => cr_rev _ _ _ _
theorem sym (x y z w : X) : mass c x y z w = mass c z w x y :=
  sum_congr rfl fun _ _ => cr_swap _ _ _ _

theorem exchange (a : x ≠ y) (b : x ≠ z) (d : w ≠ y) (e : w ≠ z) (h : c y = c z) :
    mass c x y z w = mass c x z y w := by
  unfold mass
  rw [← Equiv.sum_comp (switch y z) (fun σ =>
    cr (draw c σ x) (draw c σ y) (draw c σ z) (draw c σ w))]
  apply sum_congr rfl
  intro σ _
  simp only [draw,parabola,slot,switch,Equiv.coe_fn_mk,Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne d e,
    Equiv.swap_apply_left,Equiv.swap_apply_right,h]
end MRCN.Split.Block

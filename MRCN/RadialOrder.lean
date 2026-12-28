import MRCN.PathParity

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRCN.Split

/-- At each pivot give a linear order of the unoriented rays and one bit
per ray specifying its direction. Cyclic compatibility is checked separately. -/
def turn (u v : ℕ) (i j : Bool) := decide (u < v) == (i == j)

theorem turn_rev {u v : ℕ} (h : u ≠ v) (i j : Bool) :
    turn v u j i = !turn u v i j := by
  unfold turn
  rcases lt_or_gt_of_ne h with h|h <;> simp [h,h.not_gt] <;> cases i <;> cases j <;> decide

private theorem switch_bits : ∀ a b c d e f i j k l : Bool,
    varied (a == d) (b == e) (c == f) →
    varied ((a == (i == j)) == (d == (l == k)))
      ((b == (j == k)) == (e == (l == i)))
      ((c == (k == i)) == (f == (l == j))) := by
  unfold varied
  decide +kernel

theorem turn_gp {a b c d : ℕ} (nd : [a,b,c,d].Nodup) (i j k l : Bool) :
    varied (turn a b i j == turn d c l k) (turn b c j k == turn d a l i)
      (turn c a k i == turn d b l j) := by
  apply switch_bits
  simp at nd
  unfold varied
  by_contra! h
  have x := Bool.eq_iff_iff.mp h.1
  have y := Bool.eq_iff_iff.mp h.2
  simp only [beq_iff_eq,decide_eq_decide] at x y
  omega

structure Radial (X : Type) where
  key : X → X → ℕ
  dir : X → X → Bool
  sep : ∀ p a b, [p,a,b].Nodup → key p a ≠ key p b
  rotate : ∀ p a b, [p,a,b].Nodup →
    turn (key a b) (key a p) (dir a b) (dir a p) =
      turn (key p a) (key p b) (dir p a) (dir p b)

namespace Radial
variable {X : Type} (r : Radial X)

def turns : Turns X where
  side p a b := turn (r.key p a) (r.key p b) (r.dir p a) (r.dir p b)
  cyc := r.rotate
  rev p a b h := by
    rw [turn_rev (r.sep a b p (by simp at *; grind)),r.rotate _ _ _ h]
  gp p q a b c h := by
    simp at h
    rw [r.rotate p a b (by simp; grind),r.rotate p b c (by simp; grind),
      r.rotate p c a (by simp; grind)]
    apply turn_gp
    simp
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    all_goals apply r.sep; simp; grind

theorem positive {p : X} (h : ∀ x, r.dir p x = true) (a b : X) :
    r.turns.side p a b = decide (r.key p a < r.key p b) := by
  simp [turns,turn,h]

theorem hull {p : X} (h : ∀ x, r.dir p x = true) : r.turns.extreme p := by
  intro a b c nd
  simp at nd
  have ab := r.sep p a b (by simp; grind)
  have bc := r.sep p b c (by simp; grind)
  have ca := r.sep p c a (by simp; grind)
  unfold Turns.inside
  rw [r.turns.cyc p a b (by simp; grind),r.turns.cyc p b c (by simp; grind),
    r.turns.cyc p c a (by simp; grind),r.positive h,r.positive h,r.positive h]
  simp only [three,Bool.and_eq_false_iff,beq_eq_false_iff_ne,ne_eq,decide_eq_decide]
  omega

end Radial
end MRCN.Split

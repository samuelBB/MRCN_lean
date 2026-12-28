import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr

/- Basic affine predicates. Signs are strict; a zero is never counted as a crossing. -/
set_option autoImplicit false
namespace MRCN
abbrev Pt := ℝ × ℝ
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

def Form.val (f : Form) (p : Pt) := f.a*p.1 + f.b*p.2 + f.c
def join (p q : Pt) : Form :=
  ⟨p.2-q.2, q.1-p.1, p.1*q.2-p.2*q.1⟩
def det (p q r : Pt) := (join p q).val r
def Cross (a b c d : Pt) : Prop :=
  det a b c * det a b d < 0 ∧ det c d a * det c d b < 0

theorem det_rotate (a b c : Pt) : det a b c = det b c a := by
  unfold det join Form.val
  dsimp
  ring

theorem det_swap (a b c : Pt) : det a b c = -det b a c := by
  unfold det join Form.val
  dsimp
  ring

theorem diffSide {a b : ℝ} (h : a*b < 0) :
    (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
  exact mul_neg_iff.mp h

theorem nonzero_end {a b : ℝ} (h : a*b < 0) : a ≠ 0 :=
  fun he => by rw [he,zero_mul] at h; exact (lt_irrefl _ h)

end MRCN

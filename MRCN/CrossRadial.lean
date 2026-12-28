import MRCN.CrossChart
import Mathlib.Data.Prod.Lex

/-! # Reading radial orders from single-crossing curves
On a finite XCross configuration order the supports through p by height at
x(p)+1. Break ties by abscissa of the other label, including on a support
carrying several vertices. The goal is agreement on every nonzero side.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear.XCross
open Finset
variable {X : Type} (M : XCross X)

def rayHeight (p a : X) := M.fn (p,a) ((M.pt p).1 + 1)
def rayDir (p a : X) := decide ((M.pt p).1 ≤ (M.pt a).1)
def ray (p a : X) : ℝ ×ₗ ℝ := toLex (M.rayHeight p a,(M.pt a).1)

theorem ray_inj (p : X) : Function.Injective (M.ray p) := by
  intro a b h
  exact M.x_inj (congrArg Prod.snd (toLex.injective h))

theorem dir_flip {p a : X} (h : p ≠ a) : M.rayDir a p = !M.rayDir p a := by
  have n : (M.pt p).1 ≠ (M.pt a).1 := M.x_inj.ne h
  rcases lt_or_gt_of_ne n with l|l <;> simp [rayDir,l.le,l.not_ge]

theorem side_raw (p a b : X) :
    M.chart.side (p,a) (M.chart.vertex b) = (M.pt b).2 - M.fn (p,a) (M.pt b).1 := rfl

theorem side_swap (p a b : X) :
    M.chart.side (a,p) (M.chart.vertex b) = M.chart.side (p,a) (M.chart.vertex b) := by
  rw [side_raw,side_raw,show M.fn (a,p) = M.fn (p,a) from M.swap (p,a)]

private theorem sign_eq {u v : ℝ} (h : 0 < u*v) : signBit u = signBit v := by
  rcases mul_pos_iff.mp h with ⟨i,j⟩|⟨i,j⟩
  · simp [signBit,i,j]
  · simp [signBit,i.not_gt,j.not_gt]

/-- Away from the pivot the sign is determined by the half-plane of
the observation and the vertical order to the right. -/
theorem read_side {p a b : X} (h : p ≠ b) (ne : M.fn (p,a) ≠ M.fn (p,b)) :
    M.rayHeight p a ≠ M.rayHeight p b ∧
    signBit (M.chart.side (p,a) (M.chart.vertex b)) =
      (decide (M.rayHeight p a < M.rayHeight p b) == M.rayDir p b) := by
  obtain ⟨x,s,_,pos⟩ := M.cross _ _ ne
  have pivot : (M.pt p).1 = x :=
    M.meet_eq pos ((M.through (p,a)).trans (M.through (p,b)).symm)
  subst x
  have r := pos ((M.pt p).1 + 1) (by linarith)
  rw [add_sub_cancel_left,mul_one] at r
  change 0 < s * (M.rayHeight p b - M.rayHeight p a) at r
  have gap := (mul_ne_zero_iff.mp r.ne').2
  refine ⟨(sub_ne_zero.mp gap).symm,?_⟩
  have xb : (M.pt b).1 ≠ (M.pt p).1 := M.x_inj.ne h.symm
  have w := pos (M.pt b).1 xb
  have ev : M.fn (p,b) (M.pt b).1 = (M.pt b).2 := M.through' (p,b)
  rw [ev] at w
  rw [side_raw,← sign_eq w,← bit_mul (mul_ne_zero_iff.mp r.ne').1 (sub_ne_zero.mpr xb),
    sign_eq r]
  simp [signBit,sub_pos,rayDir,le_iff_lt_or_eq,Ne.symm xb]

variable [Fintype X]

def rayKey (p a : X) := (univ.filter fun b => M.ray p b < M.ray p a).card

theorem rayKey_lt {p a b : X} :
    M.rayKey p a < M.rayKey p b ↔ M.ray p a < M.ray p b := by
  have inc : ∀ i j, M.ray p i < M.ray p j → M.rayKey p i < M.rayKey p j := by
    intro i j h
    apply card_lt_card
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩
    · intro sub
      exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  refine ⟨fun h => ?_,inc a b⟩
  rcases lt_trichotomy (M.ray p a) (M.ray p b) with l|l|l
  · exact l
  · exact (h.ne (congrArg (M.rayKey p) (M.ray_inj p l))).elim
  · exact (h.not_gt (inc b a l)).elim

theorem rayKey_inj (p : X) : Function.Injective (M.rayKey p) := by
  intro a b eq
  exact M.ray_inj p (le_antisymm (le_of_not_gt fun h => eq.symm.not_lt (M.rayKey_lt.mpr h))
    (le_of_not_gt fun h => eq.not_lt (M.rayKey_lt.mpr h)))

def orientation (p a b : X) :=
  turn (M.rayKey p a) (M.rayKey p b) (M.rayDir p a) (M.rayDir p b)

theorem orientation_side {p a b : X} (pb : p ≠ b)
    (nz : M.chart.side (p,a) (M.chart.vertex b) ≠ 0) :
    M.orientation p a b = (M.rayDir p a == signBit (M.chart.side (p,a) (M.chart.vertex b))) := by
  have ne : M.fn (p,a) ≠ M.fn (p,b) := by
    intro eq
    apply nz
    rw [side_raw,eq]
    exact sub_eq_zero.mpr (M.through' (p,b)).symm
  obtain ⟨gap,s⟩ := M.read_side pb ne
  have lt : M.rayKey p a < M.rayKey p b ↔ M.rayHeight p a < M.rayHeight p b := by
    rw [rayKey_lt,ray,ray,Prod.Lex.toLex_lt_toLex]
    simp [gap]
  have bits : ∀ u v w : Bool, (u == (v == w)) = (v == (u == w)) := by decide
  simp only [orientation,turn,lt,s]
  exact bits _ _ _

end MRCN.Split.Pseudolinear.XCross

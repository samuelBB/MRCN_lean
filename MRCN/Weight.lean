import MRCN.Unweighted
set_option autoImplicit false
noncomputable section
namespace MRCN.Weighted
open Finset Graph
open scoped Classical
variable {X E I J : Type}

/-- A finite simple graph will be supplied separately, together with
positive integer edge weights. Ordered pairs count each crossing twice. -/
def score [Fintype E] (G : E → X × X) (w : E → ℕ) (d : X → Pt) : ℝ :=
  (∑ i, ∑ j, (w i : ℝ) * w j * mark
    (Proper (d (G i).1) (d (G i).2) (d (G j).1) (d (G j).2))) / 2

def sumScore [Fintype E] (w : E → ℕ) (e : E → Edge) :=
  (∑ i, ∑ j, (w i : ℝ)*w j*hit (e i) (e j))/2

theorem asSum [Fintype E] (G : E → X × X) (w : E → ℕ) (d : X → Pt) :
    score G w d = sumScore w (draw G d) := by
  simp only [score,proper_iff]; rfl

theorem improve [Fintype X] [Fintype E] (G : E → X × X) (w : E → ℕ) (d : X → Pt) :
    ∃ d', gp d' ∧ score G w d ≤ score G w d' := by
  obtain ⟨d',g,mono⟩ := perturb d
  simp only [asSum,sumScore]
  exact ⟨d',g,div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mono (G i).1 (G i).2 (G j).1 (G j).2) (by positivity)) (by norm_num)⟩

def mass [Fintype E] (w : E → ℕ) : ℝ := ∑ i, (w i : ℝ)

theorem bounds [Fintype E] (w : E → ℕ) (e : E → Edge) :
    0 ≤ sumScore w e ∧ sumScore w e ≤ (mass w)^2 := by
  have u : (∑ i, ∑ j, (w i : ℝ)*w j*hit (e i) (e j)) ≤ mass w ^ 2 := by
    rw [mass,pow_two,sum_mul]
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_of_le_one_right (show (0:ℝ) ≤ (w i:ℝ)*w j by positivity) (mark_le _)
  unfold sumScore
  exact ⟨div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (mark_nn _)) (by norm_num),by linarith only [u,sq_nonneg (mass w)]⟩

def against [Fintype J] (t : J → ℕ) (f : J → Edge) (e : Edge) :=
  ∑ j, (t j:ℝ)*hit e (f j)

theorem split_score [Fintype I] [Fintype J] (w : I → ℕ) (t : J → ℕ)
    (e : I → Edge) (f : J → Edge) :
    sumScore (Sum.elim w t) (Sum.elim e f) =
      sumScore w e + (∑ i, (w i:ℝ)*against t f (e i)) + sumScore t f := by
  have rev : (∑ j, ∑ i, (t j:ℝ)*w i*hit (f j) (e i)) =
      ∑ i, ∑ j, (w i:ℝ)*t j*hit (e i) (f j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm (t j:ℝ),hit,hit,cr_swap]
  simp only [sumScore,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,rev,
    against,mul_sum,← mul_assoc]
  ring

def top [Fintype I] (w : I → ℕ) :=
  (∑ i, ∑ j, if i = j then 0 else (w i:ℝ)*w j)/2

theorem cores_le [Fintype I] (w : I → ℕ) (e : I → Edge) :
    sumScore w e ≤ top w := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · subst j; simp [hit,cr,mark,Cross]
  · exact mul_le_of_le_one_right (by positivity) (mark_le _)

theorem cores_eq [Fintype I] (w : I → ℕ) (e : I → Edge)
    (all : ∀ i j, i ≠ j → Cross (e i).1 (e i).2 (e j).1 (e j).2) :
    sumScore w e = top w := by
  unfold sumScore top
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · subst j; simp [hit,cr,mark,Cross]
  · simp [hit,cr,mark,all i j ‹i ≠ j›]
end MRCN.Weighted

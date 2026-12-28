import MRCN.Edges
set_option autoImplicit false
noncomputable section
open Finset
namespace MRCN.Graph
open Strip

def Same (a b : ℝ) := (0 < a → 0 < b) ∧ (a < 0 → b < 0)
theorem keep {a b c d : ℝ} (h : Same a b) (g : Same c d) (e : a*c < 0) : b*d < 0 := by
  rcases diffSide e with ⟨r,s⟩|⟨r,s⟩
  · exact mul_neg_of_pos_of_neg (h.1 r) (g.2 s)
  · exact mul_neg_of_neg_of_pos (h.2 r) (g.1 s)

theorem largePos {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Large fun t => 0 < (t*a+b)*t+c := by
  obtain ⟨K,hK⟩ := dominate ha (1-b)
  refine ⟨max K (max 0 (-c)),fun t e => ?_⟩
  rw [max_lt_iff,max_lt_iff] at e
  have s : 1 < t*a+b := by linarith [hK t e.1]
  linarith [mul_lt_mul_of_pos_right s e.2.1,e.2.2]

theorem quad (a b c : ℝ) :
    Large fun t => Same a ((t*a+b)*t+c) ∧ (c ≠ 0 → (t*a+b)*t+c ≠ 0) := by
  rcases lt_trichotomy a 0 with h|h|h
  · obtain ⟨K,g⟩ := largePos (neg_pos.mpr h) (-b) (-c)
    refine ⟨K,fun t e => ?_⟩
    have y : (t*a+b)*t+c < 0 := by linarith [g t e]
    exact ⟨⟨fun r => (h.not_gt r).elim,fun _ => y⟩,fun _ => y.ne⟩
  · subst a
    by_cases hc : c = 0
    · exact ⟨0,fun t _ => ⟨⟨fun r => (lt_irrefl _ r).elim,fun r => (lt_irrefl _ r).elim⟩,fun hn => (hn hc).elim⟩⟩
    obtain ⟨K,g⟩ := eventually_far b c 0 (by
      by_cases f : b = 0
      · right; exact abs_pos.mpr (by assumption)
      · exact Or.inl f)
    exact ⟨K,fun t e => ⟨⟨fun r => (lt_irrefl _ r).elim,fun r => (lt_irrefl _ r).elim⟩,
      fun _ => by simpa [mul_comm] using (abs_pos.mp (g t e))⟩⟩
  · obtain ⟨K,g⟩ := largePos h b c
    exact ⟨K,fun t e => ⟨⟨fun _ => g t e,fun r => (h.not_gt r).elim⟩,fun _ => (g t e).ne'⟩⟩

variable {X : Type} [Fintype X]
def idx (i : X) : ℝ := (Fintype.equivFin X i).val
theorem inj : Function.Injective (@idx X _) := by
  intro i j e
  exact (Fintype.equivFin X).injective (Fin.ext (Nat.cast_injective (R:=ℝ) e))

def gp (d : X → Pt) := Function.Injective d ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det (d i) (d j) (d k) ≠ 0

/-- Dilation plus a fixed parabola perturbation. The top coefficient is
the old determinant and the constant coefficient is Vandermonde. -/
def move (d : X → Pt) (t : ℝ) (i : X) : Pt :=
  (t*(d i).1 + idx i, t*(d i).2 + (idx i)^2)

theorem triples (d : X → Pt) (i j k : X) :
    Large fun t => Same (det (d i) (d j) (d k)) (det (move d t i) (move d t j) (move d t k)) ∧
      (i ≠ j → j ≠ k → i ≠ k → det (move d t i) (move d t j) (move d t k) ≠ 0) := by
  let c := (idx j-idx i)*(idx k-idx i)*(idx k-idx j)
  let a := det (d i) (d j) (d k)
  let b := det (move d 1 i) (move d 1 j) (move d 1 k) - a - c
  have eq (t : ℝ) : det (move d t i) (move d t j) (move d t k) = (t*a+b)*t+c := by
    simp only [move,b,a,c,det,join,Form.val]; ring
  obtain ⟨K,h⟩ := quad a b c
  refine ⟨K,fun t e => ?_⟩
  dsimp only
  rw [eq]
  refine ⟨(h t e).1,fun ij jk ik => (h t e).2 ?_⟩
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (inj.ne ij.symm))
    (sub_ne_zero.mpr (inj.ne ik.symm))) (sub_ne_zero.mpr (inj.ne jk.symm))

theorem separate (d : X → Pt) (i j : X) :
    Large fun t => i ≠ j → move d t i ≠ move d t j := by
  by_cases e : i = j
  · exact ⟨0,fun _ _ ne => (ne e).elim⟩
  obtain ⟨K,h⟩ := eventually_far ((d i).1-(d j).1) (idx i-idx j) 0
    (.inr (abs_pos.mpr (sub_ne_zero.mpr (inj.ne e))))
  refine ⟨K,fun t p _ eq => abs_pos.mp (h t p) ?_⟩
  have y := congrArg Prod.fst eq
  simp only [move] at y
  linarith

theorem perturb (d : X → Pt) :
    ∃ d' : X → Pt, gp d' ∧ ∀ i j k l,
    cr (d i) (d j) (d k) (d l) ≤ cr (d' i) (d' j) (d' k) (d' l) := by
  obtain ⟨t,_,s,h⟩ := pick (both
    (allLarge fun i => allLarge fun j => separate d i j)
    (allLarge fun i => allLarge fun j => allLarge fun k => triples d i j k))
  refine ⟨move d t, ⟨fun {i j} eq => Classical.byContradiction fun ne => s i j ne eq,
                     fun i j k => (h i j k).2⟩, ?_⟩
  intro i j k l
  unfold cr mark
  split
  · rename_i e
    have y : Cross (move d t i) (move d t j) (move d t k) (move d t l) :=
      ⟨keep (h i j k).1 (h i j l).1 e.1,keep (h k l i).1 (h k l j).1 e.2⟩
    rw [if_pos y]
  · exact mark_nn _

theorem general {E : Type} [Fintype E] (e : E → X × X) (d : X → Pt) :
    ∃ d' : X → Pt, gp d' ∧ total (draw e d) ≤ total (draw e d') := by
  obtain ⟨d',hg,mono⟩ := perturb d
  exact ⟨d',hg,div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mono (e i).1 (e i).2 (e j).1 (e j).2) (by norm_num)⟩
end MRCN.Graph

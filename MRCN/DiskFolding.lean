import MRCN.OrderSweep
import MRCN.DiskPreserve
import MRCN.PseudolinearSweep

/-! Folding for every round disk drawing, without
a chart, an arrangement extension or a parallel sweep. The completion of a
drawing gives an order type, and `Turns.exists_sweep` supplies the order. -/
set_option autoImplicit false
namespace MRCN.Split
open Finset
variable {X I : Type} [Fintype X] [Fintype I] (G : I → Pair X)

omit [Fintype X] in
/-- Summing over ranked pairs agrees with half the symmetric sum. -/
theorem ranked_total {T : Test X} (a : Law T) (w : I → ℝ) :
    (∑ i, ∑ j, if rank i < rank j then w i*w j*mark (T (G i) (G j)) else 0) = Fold.total G w T := by
  let f (i j : I) := w i*w j*mark (T (G i) (G j))
  let h (i j : I) := if rank i < rank j then f i j else 0
  have pair (i j : I) : f i j = h i j + h j i := by
    rcases lt_trichotomy (rank i) (rank j) with less | equal | greater
    · simp [h, less, less.not_gt]
    · obtain rfl := rank_inj equal
      have no : ¬T (G i) (G i) := fun t => (a.disjoint _ _ t).1 rfl
      simp [h, f, mark, no]
    · have e : mark (T (G i) (G j)) = mark (T (G j) (G i)) := by rw [propext (a.symm (G i) (G j))]
      simp only [h, f, greater, greater.not_gt, if_true, if_false, zero_add, e]
      ring
  change (∑ i, ∑ j, h i j) = (∑ i, ∑ j, f i j) / 2
  simp_rw [pair, sum_add_distrib]
  rw [sum_comm (f := fun i j => h j i)]
  ring

namespace Pseudolinear.Disk
variable {G} {arc : I → unitInterval → Pt}

/-- The weighted count of a drawing is at most that of its completion. -/
theorem Drawing.total_le (D : Drawing G arc) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ t : Turns X, t.Acyclic ∧ D.total w ≤ Fold.total G w t.cross := by
  obtain ⟨t, ac, preserve⟩ := D.completion
  refine ⟨t, ac, ?_⟩
  rw [← ranked_total G t.law w]
  unfold Drawing.total
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : rank i < rank j
  · simp only [if_pos h]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
    by_cases p : D.Proper i j
    · simp [mark, p, preserve i j p]
    · simpa [mark, p] using mark_nn (t.cross (G i) (G j))
  · simp only [if_neg h, le_refl]

/-- Every disk drawing has a convex drawing with at least half its
crossing count, for all nonnegative product weights. -/
theorem Drawing.folding (D : Drawing G arc) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ d : X → Pt, Lattice.Generic d ∧ (∃ q, Function.Injective q ∧ curve q d) ∧
      D.total w ≤ 2 * Fold.total G w (geom d) := by
  obtain ⟨t, ac, le⟩ := D.total_le w hw
  obtain ⟨d, gd, c, h⟩ := t.folding G ac w hw
  exact ⟨d, gd, c, le.trans h⟩

end Pseudolinear.Disk
end MRCN.Split

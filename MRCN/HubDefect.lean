import MRCN.Folding
import MRCN.CutGap
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Hub
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}
variable [Fintype I] (G : I → Pair X) (x : X)

theorem counted_pairs :
    (∑ i, ∑ j, mark (separate (G i) (G j))) = 2*(independent G:ℝ) := by
  have a := twice (fun i j => separate (G i) (G j))
    (fun _ _ => separate_comm _ _) (fun _ t => t.1 rfl)
  have e (p : Prop) : mark p = (tick p:ℝ) := by by_cases h : p <;> simp [mark,tick,h]
  simp only [e]
  unfold independent score
  unfold tally at a
  exact_mod_cast a.symm

end MRCN.Split.Hub

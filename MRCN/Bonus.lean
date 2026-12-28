import MRCN.Instance
import MRCN.Signs
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
noncomputable section
open Finset
namespace MRCN.Example
/-- Count the pairs eligible for each of the two topological bonuses.
These sums do not assert that the crossings exist. -/
def other : ℕ :=
  ∑ i, ∑ j, if (i : I) < j then
    ∑ v ∈ used i, ((used j).erase v).card else 0
def same : ℕ :=
  ∑ i, 2 * ((used i).filter fun v => pol i v).card *
    ((used i).filter fun v => pol i v = false).card

theorem bonuses : other = 1525 ∧ same = 244 := by decide +kernel

theorem gap_if_placed (pl : ℝ)
    (placement : target fixed + (other:ℝ) + (same:ℝ) ≤ pl) (d : Graph.Vertex fixed → Pt) :
    Graph.properCount fixed 0 1 d + 104 ≤ pl := by
  have e : target fixed = 807658272 := target_value _
  rw [e,bonuses.1,bonuses.2] at placement
  norm_num at placement
  linarith only [actual_upper d,placement]
end MRCN.Example

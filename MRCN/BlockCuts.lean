import MRCN.BlockTotal
import MRCN.Concentration
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Block
open Finset
open scoped Classical

variable {X I : Type} [Fintype I] (G : I → Pair X) (Z : X → Prop)

def outsideEdges := univ.filter fun i => ¬Z (G i).1 ∧ ¬Z (G i).2
def outsideCut (c : X → Bool) : ℝ :=
  ∑ i ∈ outsideEdges G Z, mark (c (G i).1 ≠ c (G i).2)

end MRCN.Split.Block

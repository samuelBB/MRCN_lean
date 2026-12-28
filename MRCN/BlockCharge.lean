import MRCN.BlockPairs
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.Block
open Finset Fold
open scoped Classical
variable {X I : Type} [Fintype X]

theorem avg_nn {k : ℕ} (c : X → Fin k) (x y z w : X) : 0 ≤ avg c x y z w :=
  div_nonneg (sum_nonneg fun _ _ => mark_nn _) (Nat.cast_nonneg _)

end MRCN.Split.Block

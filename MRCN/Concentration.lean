import MRCN.DegreeMass
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace MRCN.Split.Mass
open Finset Graph Lattice
open scoped Classical
variable {X I : Type}
variable [Fintype I] [Fintype X] (G : I → Pair X)

omit [Fintype X] in
theorem cap_sq (S : Finset X) (c : ℝ) (h : ∀ v ∈ S, deg G v ≤ c) :
    ∑ v ∈ S, deg G v * deg G v ≤ c * ∑ v ∈ S, deg G v := by
  rw [mul_sum]
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (h v hv) (deg_nonneg G v)

end MRCN.Split.Mass

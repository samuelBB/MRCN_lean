import MRCN.BlockCharge
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace MRCN.Split.Block
open Finset Fold
open scoped Classical
section
variable {X I : Type} [Fintype X] [Fintype I] {k : ℕ} (c : X → Fin k) (G : I → Pair X)

def mean := (∑ σ : Equiv.Perm X, Precision.crossings G (draw c σ)) /
    (Fintype.card (Equiv.Perm X):ℝ)

theorem mean_eq :
    (∑ i, ∑ j, avg c (G i).1 (G i).2 (G j).1 (G j).2) = 2*mean c G := by
  let f (i j : I) (σ : Equiv.Perm X) :=
    cr (draw c σ (G i).1) (draw c σ (G i).2) (draw c σ (G j).1) (draw c σ (G j).2)
  have e : (∑ i, ∑ j, ∑ σ, f i j σ) = ∑ σ, ∑ i, ∑ j, f i j σ := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun σ i => ∑ j, f i j σ)]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [avg,mass,← sum_div]
  rw [e]
  simp only [mean,Precision.crossings,Graph.proper_iff,← sum_div,f,cr]
  ring

end
end MRCN.Split.Block

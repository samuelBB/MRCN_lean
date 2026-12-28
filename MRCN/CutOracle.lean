import MRCN.SmallOrders
set_option autoImplicit false
noncomputable section
namespace MRCN.Split.Mass
open Finset
open scoped Classical

variable {X I Ω : Type} [Fintype I] [Fintype Ω] (G : I → Pair X)

def restrictEdges (edges : Finset I) (i : edges) : Pair X := G i.val

omit [Fintype I] in
theorem restrict_simple (g : Graph.Simple G) (edges : Finset I) :
    Graph.Simple (restrictEdges G edges) :=
  ⟨fun i => g.1 i.val,g.2.1.comp Subtype.val_injective,fun i j => g.2.2 i.val j.val⟩

theorem cut_restrict (Z : X → Prop) (c : X → Bool) :
    (cut (restrictEdges G (Block.outsideEdges G Z)) c : ℝ) = Block.outsideCut G Z c := by
  simp only [cut,Block.outsideCut,restrictEdges,Nat.cast_sum]
  rw [sum_coe_sort (Block.outsideEdges G Z)
    (fun i : I => (tick (c (G i).1 ≠ c (G i).2):ℝ))]
  apply sum_congr rfl
  intro i _
  by_cases h : c (G i).1 = c (G i).2 <;> simp [mark,tick,h]

/-- The optimizer is queried on edge restrictions of the input graph.
The seed distribution can be shared across queries. -/
structure CutOracle where
  weight : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ weight ω
  normalized : ∑ ω, weight ω = 1
  run : Finset I → Ω → X → Bool
  ratio : ∀ (edges : Finset I) (c : X → Bool),
    0.878 * (cut (restrictEdges G edges) c : ℝ) ≤
      ∑ ω, weight ω * cut (restrictEdges G edges) (run edges ω)

end MRCN.Split.Mass

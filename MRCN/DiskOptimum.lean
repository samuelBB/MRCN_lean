import MRCN.DiskPreserve
import MRCN.TurnRepresentation

/-! # The attained optimum for the round disk model
The completion is combinatorial. The new uniform realization may add
crossings and need not have the original parametrizations. No projective
quotient identification is assumed or proved here.
-/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.Pseudolinear.Disk
open Finset
variable {X I : Type} [Fintype X] [Fintype I] {G : I → Pair X}
  {arc : I → unitInterval → Pt}

theorem Drawing.upper (D : Drawing G arc) :
    D.total (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
  obtain ⟨t,ac,preserve⟩ := D.completion
  obtain ⟨a,ok,E,exactly⟩ := disk_representation D.simple t ac
  have bound : E.total (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
    rw [E.total_eq]
    exact (ok.marked D.simple).upper
  apply le_trans _ bound
  unfold Drawing.total
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : rank i < rank j
  · simp only [if_pos h,one_mul]
    by_cases p : D.Proper i j
    · have q := (exactly i j).mpr (preserve i j p)
      simp [mark,p,q]
    · simpa [mark,p] using mark_nn (E.Proper i j)
  · simp only [if_neg h,le_refl]

/-- Unit weights count each independent pair once. -/
theorem optimum (simple : Graph.Simple G) :
    IsGreatest {v : ℝ | ∃ a, ∃ D : Drawing G a, D.total (fun _ => 1) = v}
      (opt abstractOrders G : ℝ) := by
  refine ⟨realizes_abstract simple,?_⟩
  rintro _ ⟨a,D,rfl⟩
  exact D.upper

end MRCN.Split.Pseudolinear.Disk

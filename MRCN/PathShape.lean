import MRCN.Subdivide
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Split.Chain
open Finset Band
open scoped Classical
variable {V I : Type} (G : I → Pair V)

variable (i : I)
theorem path_simple (g : Graph.Simple G) : Graph.Simple (path G i) := by
  refine ⟨?_,?_,?_⟩
  · rintro (a|(_|_))
    · by_cases h : a = i <;> simp [path,h,lift,L,g.1]
    all_goals simp [path,L,R]
  · rintro (a|(_|_)) (b|(_|_)) e
    · by_cases h : a = i <;> by_cases k : b = i <;>
        simp [path,h,k,lift,L,Prod.mk.injEq] at e ⊢
      exact g.2.1 (Prod.ext e.1 e.2)
    all_goals first | rfl | (by_cases h : a = i <;> simp [path,h,lift,L,R] at e) |
      (by_cases h : b = i <;> simp [path,h,lift,L,R] at e) | simp [path,L,R] at e
  · rintro (a|(_|_)) (b|(_|_)) e
    · by_cases h : a = i <;> by_cases k : b = i <;>
        simp [path,h,k,lift,L] at e
      exact g.2.2 a b (Prod.ext e.1 e.2)
    all_goals first | (by_cases h : a = i <;> simp [path,h,lift,L,R] at e) |
      (by_cases h : b = i <;> simp [path,h,lift,L,R] at e) | simp [path,L,R] at e

variable [Fintype I]
theorem old_degree (g : Graph.Simple G) (x : V) :
    degree (path G i) (.inl x) = degree G x := by
  have a := replace_sum G i (fun e => tick (touches x e))
    (fun e => tick (touches (.inl x) e)) (by intro e;simp [touches])
  have b := g.1 i
  unfold degree
  by_cases h : (G i).1 = x
  · have k : (G i).2 ≠ x := fun e => b (h.trans e.symm)
    simpa [touches,L,R,h,k,tick] using a
  · simp [touches,L,R,h,tick] at a ⊢
    omega

theorem new_degree (b : Bool) : degree (path G i) (.inr b) = 2 := by
  have a := replace_sum G i (fun _ => 0) (fun e => tick (touches (.inr b) e))
    (by intro e;simp [touches,tick])
  cases b <;> simpa [degree,touches,L,R,tick] using a
end MRCN.Split.Chain

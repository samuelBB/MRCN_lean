import MRCN.TurnRepresentation
import MRCN.NPPackage

/-! # Cubic sign certificates for the concrete XCross threshold
The verifier and its tuple-visit cost are unchanged. On simple inputs
the general representation and marked extension bound discharge both
geometric directions, including for fewer than three labels.
-/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.ETR
open Split Split.OrderVerifier Split.Pseudolinear

theorem order_verifier_xcross {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ)
    (allowed : (Fin m → unitInterval → Pt) → Prop)
    (lo : ∀ a, crossDrawn G a → allowed a)
    (hi : ∀ a, allowed a → markedCross G a) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ a, allowed a ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) := by
  obtain ⟨⟨a,ok,eq⟩,upper⟩ := order_optimum simple allowed lo hi
  constructor
  · rintro ⟨w,_,hw⟩
    have le := (correct G k).mp ⟨toBits w,hw⟩
    exact ⟨a,ok,by rw [eq]; exact Nat.cast_le.mpr le⟩
  · rintro ⟨b,h,le⟩
    have bound : k ≤ opt abstractOrders G := Nat.cast_le.mp (le.trans (upper ⟨b,h,rfl⟩))
    obtain ⟨s,hs⟩ := (correct G k).mpr bound
    exact ⟨List.ofFn s,by simp,by simp only [verifier]; rw [toBits_ofFn]; exact hs⟩

theorem uniform_or_marked {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ) :
    ∀ allowed ∈ [crossDrawn G,markedCross (Q:=Pt) G],
      (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
        ∃ a, allowed a ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) := by
  intro allowed mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact order_verifier_xcross simple k _ (fun _ => id) (fun _ h => h.marked simple)
  · exact order_verifier_xcross simple k _ (fun _ h => h.marked simple) (fun _ => id)

end MRCN.ETR

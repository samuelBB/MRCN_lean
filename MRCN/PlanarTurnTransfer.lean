import MRCN.PlanarTurnGraph
import MRCN.OrderBridge

/-! # Theorem 3.9 threshold transfer and the geometric input for arc drawings -/
set_option autoImplicit false
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Red Finset Pseudolinear
open Bundle (multiplier cutoff graph)
variable {r : ℕ} (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

theorem abstract_decision (k : ℕ) :
    cutoff (multiplier arcs) arcs k ≤ opt abstractOrders (graph (multiplier arcs) arcs loop) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  rw [abstract_eq (multiplier arcs) arcs loop (Nat.lt_succ_self _),Bundle.reduction]

theorem straight_decision (k : ℕ) :
    cutoff (multiplier arcs) arcs k ≤ opt straight (graph (multiplier arcs) arcs loop) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  rw [straight_eq (multiplier arcs) arcs loop (Nat.lt_succ_self _),Bundle.reduction]

/-- The lower direction only needs representation of generic convex witnesses.
The upper direction uses marked extension and compatible acyclic signs. -/
theorem drawing_optimum {Q : Type} (K : ℕ)
    (large : 2 * Ln arcs * Bundle.totalWeight arcs + (Ln arcs).choose 2 < K)
    (allowed : (Edge (na K arcs) (nb r K) (len arcs) → unitInterval → Q) → Prop)
    (forward : ∀ d : Vx K arcs → Pt, ∀ g : Lattice.Generic d,
      (∃ q, Function.Injective q ∧ curve q d) →
      Represents (graph K arcs loop) allowed (Turns.euclidean g.gp))
    (backward : ∀ a, allowed a → Completes (graph K arcs loop) a) :
    IsGreatest {v : ℝ | ∃ a, allowed a ∧ arcTotal (graph K arcs loop) a (fun _ => 1) = v}
      (opt convex (graph K arcs loop) : ℝ) := by
  constructor
  · obtain ⟨R,⟨d,⟨g,c⟩,rfl⟩,best⟩ := attained convex (graph K arcs loop)
    obtain ⟨a,ok,P,top,A,⟨ext⟩,h,u⟩ := forward d g c
    exact ⟨a,ok,by rw [arc_value ext h u,(Turns.of_gp g.gp).test,best]⟩
  · rintro _ ⟨a,ok,rfl⟩
    obtain ⟨P,top,A,⟨ext⟩,t,h,ac⟩ := backward a ok
    rw [← abstract_eq K arcs loop large]
    exact arc_upper ext h ac

theorem drawing_decision {Q : Type}
    (allowed : (Edge (na (multiplier arcs) arcs) (nb r (multiplier arcs)) (len arcs) →
      unitInterval → Q) → Prop)
    (forward : ∀ d : Vx (multiplier arcs) arcs → Pt, ∀ g : Lattice.Generic d,
      (∃ q, Function.Injective q ∧ curve q d) →
      Represents (graph (multiplier arcs) arcs loop) allowed (Turns.euclidean g.gp))
    (backward : ∀ a, allowed a → Completes (graph (multiplier arcs) arcs loop) a)
    (k : ℕ) :
    (∃ a, allowed a ∧ (cutoff (multiplier arcs) arcs k : ℝ) ≤
      arcTotal (graph (multiplier arcs) arcs loop) a (fun _ => 1)) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  obtain ⟨⟨a,ok,eq⟩,upper⟩ := drawing_optimum arcs loop (multiplier arcs)
    (Nat.lt_succ_self _) allowed forward backward
  rw [← Bundle.reduction arcs loop k]
  constructor
  · rintro ⟨b,h,le⟩
    exact Nat.cast_le.mp (le.trans (upper ⟨b,h,rfl⟩))
  · intro le
    exact ⟨a,ok,by rw [eq]; exact Nat.cast_le.mpr le⟩

end MRCN.Planar.TurnFan

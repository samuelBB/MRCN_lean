import MRCN.PlanarTurnTransfer
import MRCN.CrossBounds

/-! # Theorem 3.7 optima and thresholds for x-monotone drawings
All three families, from uniform strict differences to arbitrary marked
XCross extensions, have the same attained optimum on the output graph.
The projective interpretation is a separate question.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Planar.TurnFan
open Split Red Finset Pseudolinear
open Bundle (multiplier cutoff graph)
variable {r : ℕ} (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

theorem x_optimum (K : ℕ)
    (large : 2 * Ln arcs * Bundle.totalWeight arcs + (Ln arcs).choose 2 < K)
    (allowed : (Edge (na K arcs) (nb r K) (len arcs) → unitInterval → Pt) → Prop)
    (lo : ∀ a, drawn (graph K arcs loop) a → allowed a)
    (hi : ∀ a, allowed a → markedCross (graph K arcs loop) a) :
    IsGreatest {v : ℝ | ∃ a, allowed a ∧ arcTotal (graph K arcs loop) a (fun _ => 1) = v}
      (opt convex (graph K arcs loop) : ℝ) := by
  rw [← straight_eq K arcs loop large]
  exact arc_greatest (Bundle.graph_simple K arcs loop) allowed lo hi
    ((straight_eq K arcs loop large).trans (abstract_eq K arcs loop large).symm)

theorem x_decision
    (allowed : (Edge (na (multiplier arcs) arcs) (nb r (multiplier arcs)) (len arcs) →
      unitInterval → Pt) → Prop)
    (lo : ∀ a, drawn (graph (multiplier arcs) arcs loop) a → allowed a)
    (hi : ∀ a, allowed a → markedCross (graph (multiplier arcs) arcs loop) a)
    (k : ℕ) :
    (∃ a, allowed a ∧ (cutoff (multiplier arcs) arcs k : ℝ) ≤
      arcTotal (graph (multiplier arcs) arcs loop) a (fun _ => 1)) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  obtain ⟨⟨a,ok,eq⟩,upper⟩ := x_optimum arcs loop (multiplier arcs)
    (Nat.lt_succ_self _) allowed lo hi
  rw [← Bundle.reduction arcs loop k]
  constructor
  · rintro ⟨b,h,le⟩
    exact Nat.cast_le.mp (le.trans (upper ⟨b,h,rfl⟩))
  · intro le
    exact ⟨a,ok,by rw [eq]; exact Nat.cast_le.mpr le⟩

theorem concrete_optima (K : ℕ)
    (large : 2 * Ln arcs * Bundle.totalWeight arcs + (Ln arcs).choose 2 < K) :
    let G := graph K arcs loop
    ∀ allowed ∈ [drawn G,crossDrawn G,markedCross (Q:=Pt) G],
      IsGreatest {v : ℝ | ∃ a, allowed a ∧ arcTotal G a (fun _ => 1) = v}
        (opt convex G : ℝ) := by
  intro G allowed mem
  have s := Bundle.graph_simple K arcs loop
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact x_optimum arcs loop K large _ (fun _ => id) (fun _ h => h.cross.marked s)
  · exact x_optimum arcs loop K large _ (fun _ h => h.cross) (fun _ h => h.marked s)
  · exact x_optimum arcs loop K large _ (fun _ h => h.cross.marked s) (fun _ => id)

theorem concrete_decisions (k : ℕ) :
    let K := multiplier arcs
    let G := graph K arcs loop
    ∀ allowed ∈ [drawn G,crossDrawn G,markedCross (Q:=Pt) G],
      (∃ a, allowed a ∧ (cutoff K arcs k : ℝ) ≤ arcTotal G a (fun _ => 1)) ↔
        ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  intro K G allowed mem
  have s := Bundle.graph_simple K arcs loop
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact x_decision arcs loop _ (fun _ => id) (fun _ h => h.cross.marked s) k
  · exact x_decision arcs loop _ (fun _ h => h.cross) (fun _ h => h.marked s) k
  · exact x_decision arcs loop _ (fun _ h => h.cross.marked s) (fun _ => id) k

end MRCN.Planar.TurnFan

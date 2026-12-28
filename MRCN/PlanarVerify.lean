import MRCN.PlanarNumbered

/-! # Theorem 3.9 from a loopless arc list to a numbered threshold instance
The same numbered graph and cutoff serve all four optima. A list of
bits for the uniform XCross verifier suffices at this cutoff exactly
when at most k deletions make the input acyclic.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRCN.Planar.Numbered
open Red Split Pseudolinear Finset
open Bundle (multiplier graph cutoff pathBound)
variable {r : ℕ} (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

def reduce (k : ℕ) := instanceOf (multiplier arcs) arcs loop k

theorem sizes (k : ℕ) :
    let a := reduce arcs loop k
    let L := Ln arcs
    let p := pathBound L r
    a.1 ≤ 4 + L + r + p ∧ a.2.1 ≤ 2*p + L ∧ a.2.2.2 ≤ (2*p + L)^2 + 2*arcs.length := by
  dsimp only [reduce,instanceOf,vertices,edges]
  have := Bundle.paths_le arcs
  rw [len_eq arcs loop]
  exact ⟨by omega,by omega,Bundle.cutoff_le arcs loop k⟩

theorem optima (K : ℕ)
    (large : 2 * Ln arcs * Bundle.totalWeight arcs + (Ln arcs).choose 2 < K) :
    let H := output K arcs loop
    let v := opt convex (graph K arcs loop)
    opt convex H = v ∧ opt straight H = v ∧ opt abstractOrders H = v ∧
      IsGreatest {w : ℝ | ∃ a, crossDrawn H a ∧ arcTotal H a (fun _ => 1) = w} (v:ℝ) := by
  obtain ⟨c,s,t⟩ := (numbering K arcs loop).equal (TurnFan.abstract_eq K arcs loop large)
  refine ⟨c,s,t,?_⟩
  have h := simple K arcs loop
  exact s ▸ arc_greatest h (crossDrawn _) (fun _ w => w.cross) (fun _ w => w.marked h)
    (s.trans t.symm)

theorem decisions (k : ℕ) :
    let a := reduce arcs loop k
    let fas := ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F)
    (a.2.2.2 ≤ opt convex a.2.2.1 ↔ fas) ∧
    (a.2.2.2 ≤ opt straight a.2.2.1 ↔ fas) ∧
    (ETR.PMRCN a ↔ fas) ∧ (Wire.problem a ↔ fas) := by
  obtain ⟨c,s,t,⟨arc,ok,eq⟩,ub⟩ := optima arcs loop (multiplier arcs) (Nat.lt_succ_self _)
  dsimp only [reduce,instanceOf,ETR.PMRCN,Wire.problem]
  rw [c,s,t,← Bundle.reduction arcs loop k]
  refine ⟨Iff.rfl,Iff.rfl,Iff.rfl,?_⟩
  constructor
  · rintro ⟨_,b,h,le⟩
    exact Nat.cast_le.mp (le.trans (ub ⟨b,h,rfl⟩))
  · intro le
    exact ⟨simple _ arcs loop,arc,ok,by rw [eq]; exact Nat.cast_le.mpr le⟩

theorem certificate (k : ℕ) :
    let a := reduce arcs loop k
    (∃ w : List Bool, w.length ≤ Wire.width a.1 ∧
      (Wire.verify a.2.2.1 a.2.2.2 w).1 = true) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) := by
  intro a
  rw [Wire.verify_iff]
  exact (decisions arcs loop k).2.2.2

end MRCN.Planar.Numbered

import MRCN.DiskOptimum
import MRCN.NPPackage

/-! # Sign certificates for the antipodal round disk threshold
The graph is simple by hypothesis. The verifier reads only a sign list.
The cost model counts tuple visits and excludes checking the input promise.
-/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.ETR
open Split Split.OrderVerifier Split.Pseudolinear

theorem disk_threshold {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ) :
    k ≤ opt abstractOrders G ↔
      ∃ a, ∃ D : Disk.Drawing G a, (k : ℝ) ≤ D.total (fun _ => 1) := by
  obtain ⟨⟨a,D,eq⟩,upper⟩ := Disk.optimum simple
  constructor
  · exact fun h => ⟨a,D,by rw [eq]; exact Nat.cast_le.mpr h⟩
  · rintro ⟨b,E,h⟩
    exact Nat.cast_le.mp (h.trans (upper ⟨b,E,rfl⟩))

theorem order_verifier_disk {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ a, ∃ D : Disk.Drawing G a, (k : ℝ) ≤ D.total (fun _ => 1) := by
  rw [← disk_threshold simple,← correct]
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨toBits w,hw⟩
  · rintro ⟨s,hs⟩
    exact ⟨List.ofFn s,by simp,by simp only [verifier]; rw [toBits_ofFn]; exact hs⟩

abbrev DiskInst := {a : Inst // Graph.Simple a.2.2.1}

def DiskThreshold (x : DiskInst) : Prop :=
  ∃ a, ∃ D : Disk.Drawing x.val.2.2.1 a, (x.val.2.2.2 : ℝ) ≤ D.total (fun _ => 1)

/-- Restrict the abstract verifier and both polynomial bounds to simple inputs. -/
theorem pmrcn_np_disk : NPMember DiskThreshold (fun x => asize x.val) := by
  obtain ⟨V,c,d,ok,cost⟩ := pmrcn_np
  refine ⟨fun x => V x.val,c,d,fun x => ?_,fun x => cost x.val⟩
  exact (disk_threshold x.property x.val.2.2.2).symm.trans (ok x.val)

end MRCN.ETR

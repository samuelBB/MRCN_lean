import MRCN.DiskSupports
import MRCN.DiskVerifier

/-! # Attainment and cubic certificates with parallel supports allowed -/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.Pseudolinear.Disk
variable {X I : Type} [Fintype X] [Fintype I] {G : I → Pair X}
  {arc : I → unitInterval → Pt}

theorem supports_iff : Nonempty (Supports G arc) ↔ Nonempty (Drawing G arc) := by
  constructor
  · rintro ⟨S⟩
    obtain ⟨D,_⟩ := S.enclose
    exact ⟨D⟩
  · exact fun ⟨D⟩ => ⟨D.supports⟩

theorem Supports.upper (S : Supports G arc) :
    arcTotal G arc (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
  obtain ⟨D,_⟩ := S.enclose
  rw [← D.total_eq]
  exact D.upper

theorem support_optimum (simple : Graph.Simple G) :
    IsGreatest {v : ℝ | ∃ a, Nonempty (Supports G a) ∧ arcTotal G a (fun _ => 1) = v}
      (opt abstractOrders G : ℝ) := by
  obtain ⟨a,D,h⟩ := realizes_abstract simple
  refine ⟨⟨a,⟨D.supports⟩,(D.total_eq _).symm.trans h⟩,?_⟩
  rintro _ ⟨_,⟨S⟩,rfl⟩
  exact S.upper

end MRCN.Split.Pseudolinear.Disk

namespace MRCN.ETR
open Split Split.Pseudolinear

theorem support_threshold {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ) :
    k ≤ opt abstractOrders G ↔
      ∃ a, Nonempty (Disk.Supports G a) ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) := by
  obtain ⟨⟨a,h,eq⟩,upper⟩ := Disk.support_optimum simple
  constructor
  · exact fun w => ⟨a,h,by rw [eq]; exact Nat.cast_le.mpr w⟩
  · rintro ⟨b,E,w⟩
    exact Nat.cast_le.mp (w.trans (upper ⟨b,E,rfl⟩))

theorem order_verifier_supports {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ a, Nonempty (Disk.Supports G a) ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) :=
  (order_verifier_disk simple k).trans
    ((disk_threshold simple k).symm.trans (support_threshold simple k))

def SupportThreshold (x : DiskInst) : Prop :=
  ∃ a, Nonempty (Disk.Supports x.val.2.2.1 a) ∧
    (x.val.2.2.2 : ℝ) ≤ arcTotal x.val.2.2.1 a (fun _ => 1)

theorem pmrcn_np_supports : NPMember SupportThreshold (fun x => asize x.val) := by
  obtain ⟨V,c,d,ok,cost⟩ := pmrcn_np_disk
  refine ⟨V,c,d,fun x => ?_,cost⟩
  exact (support_threshold x.property x.val.2.2.2).symm.trans
    ((disk_threshold x.property x.val.2.2.2).trans (ok x))

end MRCN.ETR

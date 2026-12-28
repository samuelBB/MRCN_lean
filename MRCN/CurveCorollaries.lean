import MRCN.CurveConfiguration
import MRCN.DiskFolding
import MRCN.DiskVerifier
import MRCN.PlanarTurnTransfer
import MRCN.PlanarCross

/-! # Certificates and planar graphs for curved drawings
The results of 3.3 and 3.7 for pseudolinear drawings in a disk with arbitrary
supporting curves.
-/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN

namespace Split
open Pseudolinear Pseudolinear.Disk

/-- A curved drawing has at most as many crossings as the best order type. -/
theorem Pseudolinear.Disk.CurveDrawing.total_le_opt {X I : Type} [Fintype X] [Fintype I]
    {G : I → Pair X} {arc : I → unitInterval → Pt} (D : CurveDrawing G arc) :
    arcTotal G arc (fun _ => 1) ≤ (opt abstractOrders G : ℝ) :=
  (curve_optimum D.simple).2 ⟨arc, ⟨D⟩, rfl⟩

variable {X : Type} [Fintype X] [DecidableEq X]

end Split

namespace ETR
open Split Split.OrderVerifier Split.Pseudolinear

/-- The threshold problem for curved drawings of a simple graph. -/
def CurveThreshold (x : DiskInst) : Prop :=
  ∃ a, Nonempty (Disk.CurveDrawing x.val.2.2.1 a) ∧
    (x.val.2.2.2 : ℝ) ≤ arcTotal x.val.2.2.1 a (fun _ => 1)

theorem curve_disk (x : DiskInst) : CurveThreshold x ↔ DiskThreshold x :=
  (Disk.curve_threshold x.property _).trans (disk_threshold x.property _)

/-- A sign list of length at most n³ certifies a curved drawing. -/
theorem order_verifier_curve {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ a, Nonempty (Disk.CurveDrawing G a) ∧ (k : ℝ) ≤ arcTotal G a (fun _ => 1) :=
  (order_verifier_disk simple k).trans
    ((disk_threshold simple k).symm.trans (Disk.curve_threshold simple k).symm)

theorem pmrcn_np_curve : NPMember CurveThreshold (fun x => asize x.val) := by
  obtain ⟨V,c,d,ok,cost⟩ := pmrcn_np_disk
  exact ⟨V,c,d,fun x => (curve_disk x).trans (ok x),cost⟩

end ETR

namespace Planar.TurnFan
open Split Red Finset Pseudolinear
open Bundle (multiplier cutoff graph)
variable {r : ℕ} (arcs : List (Fin r × Fin r)) (loop : ∀ a ∈ arcs, a.1 ≠ a.2)

/-- The planar reduction of 3.7 decides feedback arc set for curved drawings. -/
theorem curve_decision (k : ℕ) :
    (∃ a, Nonempty (Disk.CurveDrawing (graph (multiplier arcs) arcs loop) a) ∧
      (cutoff (multiplier arcs) arcs k : ℝ) ≤
        arcTotal (graph (multiplier arcs) arcs loop) a (fun _ => 1)) ↔
      ∃ F : Finset (Fin arcs.length), F.card ≤ k ∧ Acyc (keep arcs F) :=
  (Disk.curve_threshold (Bundle.graph_simple _ arcs loop) _).trans (abstract_decision arcs loop k)

end Planar.TurnFan
end MRCN

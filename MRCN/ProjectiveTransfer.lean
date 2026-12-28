import MRCN.ProjectiveCompact
import MRCN.ProjectiveChart
import Mathlib.Topology.Metrizable.Basic

/-! # From the external extension theorem to the marked optimum
Use the actual loop sets as lines. The horizon and supports are preserved
on the original quotient. The only external geometric input in the final
statements is `ExtensionTheorem` on each positive-radius quotient.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal TopologicalSpace

theorem Antipodal.plane_metrizable (R : ℝ) : MetrizableSpace (Plane R) := by
  obtain ⟨_,c,h⟩ := plane_coordinates R
  exact (c.isClosedEmbedding h).isEmbedding.metrizableSpace

variable {I X : Type} {G : I → Pair X}

namespace LoopPlane
variable {Q : Type} [EMetricSpace Q] [CompactSpace Q] (P : LoopPlane Q)

/-- The points are unchanged and each line is indexed by its compact set. -/
def closedPlane : ClosedPlane Q P.Line where
  line l := (l.val : Set Q)
  closed := P.isClosed_incidence
  join_unique := P.join_unique
  meet_unique := P.meet_unique
  chart l _ hp := ((P.loop _ l.property).punctured hp).some

/-- A non-pencil drawing supplies the three lines needed to prevent collapse
in the hyperspace. One support meets the horizon at a point missed by another. -/
theorem completable {H : Set Q} {a : I → unitInterval → Q} (M : MarkedArcs H G a)
    (ne : ¬M.Pencil) (h : H ∈ P.lines) (keep : ∀ i, M.support i ∈ P.lines) :
    M.Completable := by
  obtain ⟨o,ho⟩ := P.line_nonempty h
  obtain ⟨i,_⟩ := not_forall.mp (show ¬∀ i, o ∈ M.support i from fun all => ne ⟨o,ho,all⟩)
  obtain ⟨p,hp,u⟩ := M.horizon i
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, p ∈ M.support j from fun all => ne ⟨p,hp.2,all⟩)
  have compact := P.compactSpace_line h (keep i) (keep j) (by
    rintro q ⟨qh,qi,qj⟩
    exact hj (u q ⟨qi,qh⟩ ▸ qj))
  exact ⟨P.Line,inferInstance,compact,⟨P.closedPlane,P.toLine h,rfl⟩,
    fun k => ⟨P.toLine (keep k),rfl⟩⟩

end LoopPlane

/-- The extension theorem on one quotient supplies the marked completion there. -/
theorem ExtensionTheorem.completable [Finite I] {R : ℝ} (p : 0 < R)
    (h : ExtensionTheorem (Plane R)) {a : I → unitInterval → Plane R}
    (M : MarkedArcs (infinity R) G a) (reg : M.Regular) (ne : ¬M.Pencil) :
    M.Completable := by
  obtain ⟨P,hor,keep⟩ := h.loopPlane p M reg ne
  letI := plane_metrizable R
  letI := metrizableSpaceMetric (Plane R)
  exact P.completable M ne hor keep

theorem ExtensionTheorem.projectivePremise
    (h : ∀ R : ℝ, 0 < R → ExtensionTheorem (Plane R)) : ProjectivePremise G := by
  intro fin R p a M reg ne
  exact (h R p).completable p M reg ne

theorem marked_optimum_of_extension [Fintype X] [Fintype I] (simple : Graph.Simple G)
    (h : ∀ R : ℝ, 0 < R → ExtensionTheorem (Plane R)) :
    IsGreatest (markedScores G (fun _ => 1)) (opt abstractOrders G : ℝ) :=
  projective_optimum simple (ExtensionTheorem.projectivePremise h)

end MRCN.Split.Pseudolinear.Disk

namespace MRCN.ETR
open Split Split.Pseudolinear Disk.Antipodal

theorem order_verifier_of_extension {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (h : ∀ R : ℝ, 0 < R → Disk.ExtensionTheorem (Plane R)) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ v ∈ Disk.markedScores G (fun _ => 1), (k : ℝ) ≤ v :=
  order_verifier_projective simple (Disk.ExtensionTheorem.projectivePremise h) k

end MRCN.ETR

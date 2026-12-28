import MRCN.DeleteHorizon

/-! # From a projective completion to the marked extension premise
The remaining input concerns the existence of a compact family of lines
on the original point space, retaining the specified horizon and supports.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
variable {Q I X : Type} [TopologicalSpace Q] {H : Set Q} {G : I → Pair X}
  {a : I → unitInterval → Q}

namespace Horizon
variable {L : Type} [TopologicalSpace L] (A : Horizon H L)

include A in
theorem infinite (h : H.Nonempty) : Infinite ↥H := by
  obtain ⟨p,m⟩ := h
  have w : p ∈ A.P.line A.index := by rwa [A.marked]
  let f := A.P.chart A.index p w
  let g : ℝ → ↥H := fun x => ⟨(f x).val,Set.mem_of_subset_of_mem A.marked.subset (f x).property.1⟩
  exact Infinite.of_injective g (fun _ _ eq => f.injective (Subtype.ext (congrArg (Subtype.val : ↥H → Q) eq)))

variable [CompactSpace Q] [CompactSpace L]

theorem extend (M : MarkedArcs H G a) (o : ↥Hᶜ) (h : H.Nonempty)
    (keep : ∀ i, ∃ l, A.P.line l = M.support i) : Nonempty M.Extension := by
  have ideal (i) : ∃ d : ↥H, d.val ∈ M.support i := by
    obtain ⟨p,⟨m,b⟩,_⟩ := M.horizon i
    exact ⟨⟨p,b⟩,m⟩
  choose dir hd using ideal
  refine ⟨⟨A.infinite h,A.delete o,dir,fun i => M.liftArc i 0,hd,fun i => ?_⟩⟩
  obtain ⟨l,e⟩ := keep i
  have join : A.through (dir i) (M.liftArc i 0) = l :=
    A.through_eq _ _ (by rw [e]; exact hd i) (by rw [e]; exact M.incident i 0)
  change M.affine i = A.fiber (dir i) (M.liftArc i 0)
  rw [fiber,join,e]
  rfl

end Horizon

/-- No continuity of join or meet, direction labelling, affine coordinates
or optimizer data are assumed by this projective existence statement. -/
def MarkedArcs.Completable (M : MarkedArcs H G a) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (_ : CompactSpace L) (A : Horizon H L),
    ∀ i, ∃ l, A.P.line l = M.support i

theorem MarkedArcs.Completable.extension [CompactSpace Q] (M : MarkedArcs H G a)
    (c : M.Completable) (o : ↥Hᶜ) (h : H.Nonempty) : Nonempty M.Extension := by
  obtain ⟨L,t,k,A,keep⟩ := c
  exact A.extend M o h keep

open Antipodal

/-- Completion of every regular non-pencil marked drawing with finitely many
edges. Finiteness matches the published extension theorem, which concerns
finite arrangements; every use has finitely many edges. -/
def ProjectivePremise (G : I → Pair X) : Prop :=
  Finite I → ∀ R : ℝ, 0 < R → ∀ a, ∀ M : MarkedArcs (infinity R) G a,
    M.Regular → ¬M.Pencil → M.Completable

theorem ProjectivePremise.extension [Finite I] (h : ProjectivePremise G) :
    ExtensionPremise G := by
  intro R p arc M reg ne
  have m : (infinity R).Nonempty := by
    rw [← rim_image p]
    exact (Set.nonempty_Icc.mpr (neg_le_self (Real.sqrt_nonneg _))).image _
  obtain ⟨o,ho⟩ := (affine_connected p).nonempty
  exact (h inferInstance R p arc M reg ne).extension M ⟨o,ho⟩ m

theorem projective_optimum [Fintype X] [Fintype I] (simple : Graph.Simple G)
    (h : ProjectivePremise G) :
    IsGreatest (markedScores G (fun _ => 1)) (opt abstractOrders G : ℝ) :=
  marked_optimum simple h.extension

end MRCN.Split.Pseudolinear.Disk

namespace MRCN.ETR
open Split Split.Pseudolinear

theorem order_verifier_projective {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (h : Disk.ProjectivePremise G) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ v ∈ Disk.markedScores G (fun _ => 1), (k : ℝ) ≤ v :=
  order_verifier_marked_quotient simple h.extension k

end MRCN.ETR

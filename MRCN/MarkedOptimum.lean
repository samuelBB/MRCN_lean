import MRCN.MarkedCrossing
import MRCN.DiskWitness

/-! # Scores in the marked antipodal quotient
The lower bound and attainment need no extension theorem. For the upper
bound we expose exactly the non-pencil extension used by the projections.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal
variable {X I : Type} {G : I → Pair X}

/-- Closed embedded nonseparating loop. The domain is a nondegenerate
real interval with its endpoints glued. -/
def SimpleLoop {Q : Type} [TopologicalSpace Q] (S : Set Q) : Prop :=
  IsConnected Sᶜ ∧ ∃ d : ℝ, 0 < d ∧ ∃ l r : Set.Icc (-d) d,
    l.val = -d ∧ r.val = d ∧
    ∃ f : Quot (fun x y => x = l ∧ y = r) → Q,
      Topology.IsClosedEmbedding f ∧ Set.range f = S

structure MarkedArcs.Regular {Q : Type} [TopologicalSpace Q] {H : Set Q}
    {a : I → unitInterval → Q} (M : MarkedArcs H G a) : Prop where
  loop : ∀ i, SimpleLoop (M.support i)
  horizon : ∀ i, Switch H (M.support i)
  pairs : ∀ i j, i ≠ j → Switch (M.support i) (M.support j)

theorem Drawing.regular {a : I → unitInterval → Pt} (D : Drawing G a) :
    D.marked.Regular := by
  constructor
  · intro i
    let c := D.A.line i
    exact ⟨c.nonseparating D.A.pos,c.d,c.pos,c.leftEnd,c.rightEnd,rfl,rfl,
      c.circleMap,c.embedded_loop⟩
  · exact fun i => (D.A.line i).switches_horizon
  · exact fun i j ne => (D.A.line i).switches (D.A.cross i j ne)

/-- Only non-pencil arrangements on the specified quotient, with the
original seam retained as the infinity member, need extending. -/
def ExtensionPremise (G : I → Pair X) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ a, ∀ M : MarkedArcs (infinity R) G a,
    M.Regular → ¬M.Pencil → Nonempty M.Extension

variable [Fintype I]

def markedScores (G : I → Pair X) (w : I → ℝ) : Set ℝ :=
  {v | ∃ R : ℝ, 0 < R ∧ ∃ a, ∃ M : MarkedArcs (infinity R) G a,
    M.Regular ∧ arcTotal G a w = v}

theorem Drawing.mem_marked {a : I → unitInterval → Pt} (D : Drawing G a) (w : I → ℝ) :
    D.total w ∈ markedScores G w :=
  ⟨_,D.A.pos,_,D.marked,D.regular,(D.quotient_total w).symm⟩

theorem marked_attained {w : I → ℝ} (h : (markedScores G w).Nonempty) :
    ∃ v, IsGreatest (markedScores G w) v := by
  classical
  let val (t : I → I → Bool) : ℝ :=
    ∑ i, ∑ j, if rank i < rank j then w i * w j * mark (t i j = true) else 0
  have finite : (markedScores G w).Finite := by
    apply (Set.finite_range val).subset
    rintro _ ⟨R,_,a,_,_,rfl⟩
    refine ⟨fun i j => decide (arcCross G a i j),?_⟩
    simp only [val,arcTotal,decide_eq_true_eq]
  obtain ⟨a,m⟩ := h
  obtain ⟨v,hv,best⟩ := Finset.exists_max_image finite.toFinset id
    ⟨a,finite.mem_toFinset.mpr m⟩
  exact ⟨v,finite.mem_toFinset.mp hv,fun y hy => best y (finite.mem_toFinset.mpr hy)⟩

variable [Fintype X]

theorem marked_scores_eq (ext : ExtensionPremise G) (w : I → ℝ) :
    markedScores G w = {v | ∃ a, ∃ D : Drawing G a, D.total w = v} := by
  ext v
  constructor
  · rintro ⟨R,p,a,M,r,rfl⟩
    obtain ⟨b,D,_,e⟩ := M.transfer (ext R p a M r)
    exact ⟨b,D,e w⟩
  · rintro ⟨a,D,rfl⟩
    exact D.mem_marked w

theorem marked_optimum (simple : Graph.Simple G) (ext : ExtensionPremise G) :
    IsGreatest (markedScores G (fun _ => 1)) (opt abstractOrders G : ℝ) := by
  rw [marked_scores_eq ext]
  exact optimum simple

end MRCN.Split.Pseudolinear.Disk

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

theorem marked_optimum_gap :
    ∃ p r : ℝ,
      IsGreatest (Disk.markedScores (Graph.ends fixed 0 1) (fun _ => 1)) p ∧
      IsGreatest (Set.range (Graph.properCount fixed 0 1)) r ∧
      r = (opt straight (Graph.ends fixed 0 1) : ℝ) ∧ r + 104 ≤ p := by
  obtain ⟨_,r,⟨⟨a,D,rfl⟩,_⟩,hr,eq,gap⟩ := disk_optimum_gap
  have m := D.mem_marked (fun _ => 1)
  obtain ⟨p,hp⟩ := Disk.marked_attained ⟨_,m⟩
  exact ⟨p,r,hp,hr,eq,gap.trans (hp.2 m)⟩

end MRCN.Example.Witness

namespace MRCN.ETR
open Split Split.Pseudolinear

theorem order_verifier_marked_quotient {n m : ℕ} {G : Fin m → Pair (Fin n)}
    (simple : Graph.Simple G) (ext : Disk.ExtensionPremise G) (k : ℕ) :
    (∃ w : List Bool, w.length ≤ n^3 ∧ (verifier ⟨n,m,G,k⟩ w).1 = true) ↔
      ∃ v ∈ Disk.markedScores G (fun _ => 1), (k : ℝ) ≤ v := by
  rw [order_verifier_disk simple,Disk.marked_scores_eq ext]
  constructor
  · rintro ⟨a,D,h⟩
    exact ⟨_,⟨a,D,rfl⟩,h⟩
  · rintro ⟨_,⟨a,D,rfl⟩,h⟩
    exact ⟨a,D,h⟩

end MRCN.ETR

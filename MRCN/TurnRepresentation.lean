import MRCN.TurnTimes
import MRCN.CrossBounds
import MRCN.DiskCrossings

/-! # Order types and attained drawing optima
Every acyclic order type supplies one uniform XCross drawing and a disk
extension with exactly its crossing pairs. In the other direction the
completion bound applies even to marked extensions. The disk lower bound
does not require completing arbitrary boundary-to-boundary arrangements.
-/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.Pseudolinear
variable {I X : Type} [Fintype X] {G : I → Pair X}

/-- Realize every prescribed crossing and noncrossing on the same arcs. -/
theorem disk_representation (simple : Graph.Simple G) (t : Turns X) (ac : t.Acyclic) :
    ∃ a, crossDrawn G a ∧ ∃ D : Disk.Drawing G a,
      ∀ i j, D.Proper i j ↔ t.cross (G i) (G j) := by
  obtain ⟨M,u,c,_⟩ := t.uniform_representation ac
  let a := fun i => ⇑(M.chart.join (G i))
  have ok : crossDrawn G a := ⟨M,u,rfl⟩
  obtain ⟨D⟩ := Disk.of_crossDrawn simple ok
  obtain ⟨E⟩ := M.extension G simple u
  refine ⟨a,ok,D,fun i j => ?_⟩
  rw [D.proper_iff,show arcCross G a i j ↔ M.chart.crosses (G i) (G j) from
    cross_arcCross_iff E i j,CrossChart.same_test c u]

variable [Fintype I]

theorem crossDrawn.attains_abstract (simple : Graph.Simple G) :
    ∃ a, crossDrawn G a ∧ arcTotal G a (fun _ => 1) = (opt abstractOrders G : ℝ) := by
  obtain ⟨R,⟨t,ac,_,rfl⟩,eq⟩ := attained abstractOrders G
  obtain ⟨M,u,c,_⟩ := t.uniform_representation ac
  obtain ⟨E⟩ := M.extension G simple u
  exact ⟨_,⟨M,u,rfl⟩,by rw [cross_arc_value E c u,eq]⟩

/-- Every family between uniform drawings and marked XCross extensions
has the abstract order optimum, with no straight-optimum hypothesis. -/
theorem order_optimum (simple : Graph.Simple G)
    (allowed : (I → unitInterval → Pt) → Prop)
    (lower : ∀ a, crossDrawn G a → allowed a)
    (upper : ∀ a, allowed a → markedCross G a) :
    IsGreatest {v : ℝ | ∃ a, allowed a ∧ arcTotal G a (fun _ => 1) = v}
      (opt abstractOrders G : ℝ) := by
  obtain ⟨a,ok,eq⟩ := crossDrawn.attains_abstract simple
  refine ⟨⟨a,lower a ok,eq⟩,?_⟩
  rintro _ ⟨b,h,rfl⟩
  exact (upper b h).upper

theorem crossDrawn.optimum (simple : Graph.Simple G) :
    IsGreatest {v : ℝ | ∃ a, crossDrawn G a ∧ arcTotal G a (fun _ => 1) = v}
      (opt abstractOrders G : ℝ) :=
  order_optimum simple _ (fun _ => id) (fun _ h => h.marked simple)

theorem markedCross.optimum (simple : Graph.Simple G) :
    IsGreatest {v : ℝ | ∃ a, markedCross (Q:=Pt) G a ∧ arcTotal G a (fun _ => 1) = v}
      (opt abstractOrders G : ℝ) :=
  order_optimum simple _ (fun _ h => h.marked simple) (fun _ => id)

theorem Disk.realizes_abstract (simple : Graph.Simple G) :
    ∃ a, ∃ D : Disk.Drawing G a, D.total (fun _ => 1) = (opt abstractOrders G : ℝ) := by
  obtain ⟨a,ok,eq⟩ := crossDrawn.attains_abstract simple
  obtain ⟨D⟩ := Disk.of_crossDrawn simple ok
  exact ⟨a,D,(D.total_eq _).trans eq⟩

end MRCN.Split.Pseudolinear

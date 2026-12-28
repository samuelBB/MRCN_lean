import MRCN.DiskCrossings
import MRCN.WitnessTimes

/-! # The separation in the affine disk convention of Theorem 1.4 -/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Split.Pseudolinear.Disk

/-- Even with arbitrary real weights the score takes only finitely
many values, since it factors through a Boolean crossing table. -/
theorem attained {X I : Type} [Fintype I] {G : I → Pair X}
    {arc : I → unitInterval → Pt} (D : Drawing G arc) (w : I → ℝ) :
    ∃ m, IsGreatest {v : ℝ | ∃ a, ∃ E : Drawing G a, E.total w = v} m := by
  classical
  let val (t : I → I → Bool) : ℝ :=
    ∑ i, ∑ j, if rank i < rank j then w i * w j * mark (t i j = true) else 0
  let S := {v : ℝ | ∃ a, ∃ E : Drawing G a, E.total w = v}
  have finite : S.Finite := by
    apply (Set.finite_range val).subset
    rintro _ ⟨a,E,rfl⟩
    refine ⟨fun i j => decide (E.Proper i j),?_⟩
    simp only [val,Drawing.total,decide_eq_true_eq]
  have mem : D.total w ∈ finite.toFinset := finite.mem_toFinset.mpr ⟨arc,D,rfl⟩
  obtain ⟨m,hm,best⟩ := Finset.exists_max_image finite.toFinset id ⟨_,mem⟩
  exact ⟨m,finite.mem_toFinset.mp hm,fun v hv => best v (finite.mem_toFinset.mpr hv)⟩

end MRCN.Split.Pseudolinear.Disk

namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- One drawing in a round disk, with all supports joining antipodal
terminals and crossing exactly once, beats every straight placement by
at least 104 unordered pairs of properly crossing edges. -/
theorem drawing_gap_disk :
    ∃ arc, ∃ D : Disk.Drawing (Graph.ends fixed 0 1) arc, ∀ d : Node → Pt,
      Graph.properCount fixed 0 1 d + 104 ≤ D.total (fun _ => 1) := by
  obtain ⟨arc,drawn,gap⟩ := drawing_gap_uniform
  obtain ⟨D⟩ := Disk.of_crossDrawn graph_bound.1 drawn
  refine ⟨arc,D,fun d => ?_⟩
  rw [D.total_eq]
  exact gap d

/-- The separation already holds for the restricted class of round-disk
drawings with graph supports. Both displayed maxima are attained. -/
theorem disk_optimum_gap :
    ∃ p r : ℝ,
      IsGreatest {v : ℝ | ∃ arc, ∃ D : Disk.Drawing (Graph.ends fixed 0 1) arc,
        D.total (fun _ => 1) = v} p ∧
      IsGreatest (Set.range (Graph.properCount fixed 0 1)) r ∧
      r = (opt straight (Graph.ends fixed 0 1) : ℝ) ∧ r + 104 ≤ p := by
  obtain ⟨arc,D,h⟩ := drawing_gap_disk
  obtain ⟨p,hp⟩ := Disk.attained D (fun _ => 1)
  obtain ⟨d,_,eq,best⟩ := straight_opt (Graph.ends fixed 0 1)
  refine ⟨p,Graph.properCount fixed 0 1 d,hp,⟨⟨d,rfl⟩,?_⟩,eq,
    (h d).trans (hp.2 ⟨arc,D,rfl⟩)⟩
  rintro _ ⟨y,rfl⟩
  exact best y

end MRCN.Example.Witness

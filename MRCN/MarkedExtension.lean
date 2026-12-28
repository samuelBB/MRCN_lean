import MRCN.AffineProjection
import MRCN.PencilDrawing

/-! # The marked extension premise and the pencil exception

This is an incidence interface. Existence of the extension for a geometric
class must be proved separately. Bare incidence is insufficient.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
variable {Q X I : Type} [TopologicalSpace Q] {H : Set Q}
  {G : I → Pair X} {arc : I → unitInterval → Q}

structure MarkedArcs (H : Set Q) (G : I → Pair X) (arc : I → unitInterval → Q) where
  simple : Graph.Simple G
  pt : X → Q
  inj : Function.Injective pt
  finitePt : ∀ a, pt a ∉ H
  start : ∀ i, arc i 0 = pt (G i).1
  finish : ∀ i, arc i 1 = pt (G i).2
  cont : ∀ i, Continuous (arc i)
  embedded : ∀ i, Function.Injective (arc i)
  avoids : ∀ i t, interior t → ∀ a, arc i t ≠ pt a
  finiteArc : ∀ i t, arc i t ∉ H
  support : I → Set Q
  incident : ∀ i t, arc i t ∈ support i
  horizon : ∀ i, ∃! p, p ∈ support i ∩ H
  meet : ∀ i j, i ≠ j → ∃! p, p ∈ support i ∩ support j

namespace MarkedArcs
variable (M : MarkedArcs H G arc)

def Pencil : Prop := ∃ p ∈ H, ∀ i, p ∈ M.support i

def affine (i : I) : Set (↥Hᶜ) := {p | p.val ∈ M.support i}

def liftArc (i : I) (t : unitInterval) : ↥Hᶜ := ⟨arc i t,M.finiteArc i t⟩

/-- After deleting exactly H, the original supports are fibers in a
continuous plane with directions indexed by H. -/
structure Extension where
  infinite : Infinite ↥H
  plane : ParallelPlane (↥Hᶜ) (↥H)
  dir : I → ↥H
  base : I → ↥Hᶜ
  ideal : ∀ i, (dir i).val ∈ M.support i
  carries : ∀ i, M.affine i = plane.fiber (dir i) (base i)

theorem affine_unique (i j : I) (ne : i ≠ j) :
    (M.affine i ∩ M.affine j).Subsingleton := by
  intro p hp q hq
  exact Subtype.ext ((M.meet i j ne).unique hp hq)

theorem Extension.different (E : M.Extension) {i j : I} (ne : i ≠ j)
    (m : (M.affine i ∩ M.affine j).Nonempty) : E.dir i ≠ E.dir j := by
  obtain ⟨p,hp⟩ := m
  intro eq
  have h : (E.dir i).val ∈ M.support j := by rw [eq]; exact E.ideal j
  have w : p.val = (E.dir i).val := (M.meet i j ne).unique hp ⟨E.ideal i,h⟩
  exact p.property (w.symm ▸ (E.dir i).property)

def Extension.arcs (E : M.Extension) : AffineArcs G M.liftArc M.affine where
  simple := M.simple
  pt a := ⟨M.pt a,M.finitePt a⟩
  inj := fun _ _ e => M.inj (congrArg Subtype.val e)
  start i := Subtype.ext (M.start i)
  finish i := Subtype.ext (M.finish i)
  cont i := (M.cont i).subtype_mk _
  embedded i := fun _ _ e => M.embedded i (congrArg Subtype.val e)
  avoids i t h a e := M.avoids i t h a (congrArg Subtype.val e)
  incident := M.incident
  unique := M.affine_unique
  cross i j ne m := by
    rw [E.carries,E.carries]
    exact E.plane.separates (E.different M ne m) _ _

theorem disjoint_arcs (h : M.Pencil) {i j : I} (ne : i ≠ j) (t u : unitInterval) :
    arc i t ≠ arc j u := by
  obtain ⟨p,hp,w⟩ := h
  intro e
  have m : arc i t ∈ M.support j := e.symm ▸ M.incident j u
  have eq := (M.meet i j ne).unique ⟨M.incident i t,m⟩ ⟨w i,w j⟩
  exact M.finiteArc i t (eq.symm ▸ hp)

theorem matching (h : M.Pencil) : Function.Injective (endpoint G) := by
  have atEnd (i : I) (b : Bool) :
      arc i (if b then 1 else 0) = M.pt (endpoint G (i,b)) := by
    cases b
    · exact M.start i
    · exact M.finish i
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have same : i = j := by
    by_contra ne
    exact M.disjoint_arcs h ne _ _ ((atEnd i a).trans
      ((congrArg M.pt eq).trans (atEnd j b).symm))
  subst j
  cases a <;> cases b
  · rfl
  · exact (M.simple.1 i eq).elim
  · exact (M.simple.1 i eq.symm).elim
  · rfl

variable [Fintype X] [Fintype I]

theorem transfer (ext : ¬M.Pencil → Nonempty M.Extension) :
    ∃ a, ∃ D : Drawing G a, (∀ i j, D.Proper i j ↔ arcCross G arc i j) ∧
      ∀ w, D.total w = arcTotal G arc w := by
  suffices ∃ a, ∃ D : Drawing G a, ∀ i j, D.Proper i j ↔ arcCross G arc i j by
    obtain ⟨a,D,c⟩ := this
    exact ⟨a,D,c,fun w => by simp only [Drawing.total,arcTotal,c]⟩
  by_cases h : M.Pencil
  · obtain ⟨S⟩ := matching_supports M.simple (M.matching h)
    obtain ⟨D,_⟩ := S.enclose
    refine ⟨_,D,fun i j => ?_⟩
    rw [D.proper_iff]
    refine iff_of_false (horizontal_clear G i j) ?_
    rintro ⟨sep,_,_,t,u,_,_,e⟩
    exact M.disjoint_arcs h (fun eq => sep.1 (by rw [eq])) t u e
  obtain ⟨E⟩ := ext h
  letI := E.infinite
  have g : Nonempty (Grid M.affine) := by
    rw [funext E.carries]
    exact E.plane.exists_grid E.dir E.base
  obtain ⟨K⟩ := g
  obtain ⟨D,_,c,_⟩ := (E.arcs M).transfer K
  refine ⟨_,D,fun i j => ?_⟩
  rw [c]
  simp only [arcCross,liftArc,Subtype.mk.injEq]

theorem upper (ext : ¬M.Pencil → Nonempty M.Extension) :
    arcTotal G arc (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
  obtain ⟨_,D,_,w⟩ := M.transfer ext
  rw [← w]
  exact D.upper

end MarkedArcs
end MRCN.Split.Pseudolinear.Disk

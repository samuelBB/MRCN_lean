import MRCN.GridExchange
import MRCN.SupportOptimum

/-! # Projecting embedded arcs along a supplied grid
The existence of a grid adapted to the original supports after deleting
the marked infinity member remains an external geometry problem.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
variable {P I X : Type} [TopologicalSpace P] {G : I → Pair X}
  {arc : I → unitInterval → P} {line : I → Set P}

structure AffineArcs (G : I → Pair X) (arc : I → unitInterval → P) (line : I → Set P) where
  simple : Graph.Simple G
  pt : X → P
  inj : Function.Injective pt
  start : ∀ i, arc i 0 = pt (G i).1
  finish : ∀ i, arc i 1 = pt (G i).2
  cont : ∀ i, Continuous (arc i)
  embedded : ∀ i, Function.Injective (arc i)
  avoids : ∀ i t, interior t → ∀ a, arc i t ≠ pt a
  incident : ∀ i t, arc i t ∈ line i
  unique : ∀ i j, i ≠ j → (line i ∩ line j).Subsingleton
  cross : ∀ i j, i ≠ j → (line i ∩ line j).Nonempty → Separates (line i) (line j)

namespace AffineArcs
variable (A : AffineArcs G arc line) (K : Grid line)

def project : Supports G (fun i t => K.coord (arc i t)) where
  simple := A.simple
  pt := K.coord ∘ A.pt
  inj := K.injective.comp A.inj
  start i := congrArg K.coord (A.start i)
  finish i := congrArg K.coord (A.finish i)
  cont i := (K.x.continuous.comp (A.cont i)).prodMk (K.y.continuous.comp (A.cont i))
  sweep i := by
    intro t u e
    apply A.embedded i
    exact (K.only i _ (A.incident i t)).symm.trans
      ((congrArg (K.cut i) e).trans (K.only i _ (A.incident i u)))
  avoids i t h a e := A.avoids i t h a (K.injective e)
  fn := K.height
  onLine i t := (K.on_graph i _).mp (A.incident i t)
  pairs i j ne := K.compatible (A.unique i j ne) (A.cross i j ne)

variable [Fintype X] [Fintype I]

theorem transfer :
    ∃ D : Drawing G (fun i t => K.coord (arc i t)), D.pt = K.coord ∘ A.pt ∧
      (∀ i j, D.Proper i j ↔ arcCross G arc i j) ∧
      ∀ w, D.total w = arcTotal G arc w := by
  obtain ⟨D,h,c,_⟩ := (A.project K).transfer
  have eq (i j) : D.Proper i j ↔ arcCross G arc i j := by
    rw [c]
    simp only [arcCross,K.injective.eq_iff]
  refine ⟨D,h,eq,fun w => ?_⟩
  simp only [Drawing.total,arcTotal,eq]

include A in
theorem upper (grid : Nonempty (Grid line)) :
    arcTotal G arc (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
  obtain ⟨K⟩ := grid
  obtain ⟨D,_,_,h⟩ := A.transfer K
  rw [← h]
  exact D.upper

end AffineArcs
end MRCN.Split.Pseudolinear.Disk

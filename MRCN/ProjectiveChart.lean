import MRCN.ProjectiveHypothesis
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Field

/-! # Real charts on punctured simple loops
Choose a real representative of the removed point on the additive circle.
The open interval starting there and spanning one period parametrizes the
remaining points. This works for an arbitrary puncture, including the seam
of the original interval presentation.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Topology Set
variable {Q : Type} [TopologicalSpace Q]

private theorem interval_circle (a b p : ℝ) [Fact (0 < p)] (e : a + p = b)
    (l r : Icc a b) (hl : l.val = a) (hr : r.val = b) :
    Nonempty (AddCircle p ≃ₜ Quot (fun x y => x = l ∧ y = r)) := by
  subst b
  have rel : (fun x y => x = l ∧ y = r) = AddCircle.EndpointIdent p a := by
    funext x y
    apply propext
    constructor
    · rintro ⟨rfl,rfl⟩
      have h := AddCircle.EndpointIdent.mk (p := p) (a := a)
      convert h using 1 <;> exact Subtype.ext (by first | exact hl | exact hr)
    · intro h
      cases h
      exact ⟨Subtype.ext hl.symm,Subtype.ext hr.symm⟩
  rw [rel]
  exact ⟨AddCircle.homeoIccQuot p a⟩

private theorem punctured_circle {p : ℝ} [hp : Fact (0 < p)] (u : AddCircle p) :
    Nonempty (ℝ ≃ₜ (↑({u}ᶜ : Set (AddCircle p)))) := by
  induction u using QuotientAddGroup.induction_on with
  | _ a =>
    have pos : 0 < p / 2 := half_pos hp.out
    let f := affineHomeomorph (p / 2) (a + p / 2) pos.ne'
    have img : f '' Ioo (-1) 1 = Ioo a (a + p) := by
      unfold f
      rw [affineHomeomorph_image_Ioo _ _ _ _ pos]
      congr 1 <;> ring
    exact ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph.trans
      ((f.image _).trans ((Homeomorph.setCongr img).trans
        (AddCircle.openPartialHomeomorphCoe p a).toHomeomorphSourceTarget))⟩

/-- Removing any one point from an embedded loop gives a real chart. -/
theorem SimpleLoop.punctured {S : Set Q} (h : SimpleLoop S) {q : Q} (hq : q ∈ S) :
    Nonempty (ℝ ≃ₜ (S \ {q} : Set Q)) := by
  obtain ⟨_,d,hd,l,r,hl,hr,f,emb,rfl⟩ := h
  letI : Fact (0 < d + d) := ⟨add_pos hd hd⟩
  obtain ⟨e⟩ := interval_circle (-d) d (d+d) (by ring) l r hl hr
  let g := f ∘ e
  have hg : IsEmbedding g := emb.isEmbedding.comp e.isEmbedding
  obtain ⟨x,rfl⟩ := hq
  obtain ⟨c⟩ := punctured_circle (e.symm x)
  have img : g '' {e.symm x}ᶜ = range f \ {f x} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨e z,rfl⟩,fun h => hz (hg.injective ?_)⟩
      simpa only [g,Function.comp_apply,e.apply_symm_apply] using (show g z = f x from h)
    · rintro ⟨⟨t,rfl⟩,ht⟩
      exact ⟨e.symm t,fun h => ht (congrArg f (e.symm.injective h)), by simp [g]⟩
  exact ⟨c.trans ((hg.homeomorphImage _).trans (Homeomorph.setCongr img))⟩

end MRCN.Split.Pseudolinear.Disk

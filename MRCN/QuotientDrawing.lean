import MRCN.QuotientChord
import MRCN.MarkedExtension

/-! # Exact transfer to marked incidence in the disk quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
namespace Antipodal
variable {R : ℝ}

abbrev OpenBall (R : ℝ) := {p : Pt // normSq p < R}

def includePoint (p : OpenBall R) : Plane R := glue ⟨p.val,p.property.le⟩

theorem open_embedding : Topology.IsOpenEmbedding (includePoint (R := R)) := by
  refine .of_continuous_injective_isOpenMap (continuous_glue.comp (by fun_prop))
    (fun p _ h => Subtype.ext ((inside_eq p.property).mp h)) ?_
  intro s hs
  have quot : Topology.IsQuotientMap (glue (R := R)) := isQuotientMap_quotient_mk'
  rw [← quot.isOpen_preimage]
  have op : IsOpen {p : Pt | normSq p < R} :=
    isOpen_lt (by unfold normSq; fun_prop) continuous_const
  have eq : glue ⁻¹' (includePoint '' s) =
      (Subtype.val : Ball R → Pt) ⁻¹' (Subtype.val '' s) := by
    ext p
    constructor
    · rintro ⟨q,h,e⟩
      exact ⟨q,h,(inside_eq q.property).mp e⟩
    · rintro ⟨q,h,e⟩
      exact ⟨q,h,(inside_eq q.property).mpr e⟩
  rw [eq]
  exact (op.isOpenMap_subtype_val _ hs).preimage continuous_subtype_val

theorem affine_range : Set.range (includePoint (R := R)) = (infinity R)ᶜ := by
  ext p
  induction p using Quotient.inductionOn with
  | _ q =>
    change glue q ∈ Set.range includePoint ↔ glue q ∉ infinity R
    rw [on_infinity]
    constructor
    · rintro ⟨a,e⟩
      rw [← (inside_eq a.property).mp e]
      exact a.property.ne
    · exact fun h => ⟨⟨q.val,q.property.lt_of_ne h⟩,rfl⟩

end Antipodal

open Antipodal
namespace Drawing
variable {X I : Type} {G : I → Pair X} {arc : I → unitInterval → Pt} (D : Drawing G arc)

def quotientArc (i : I) (t : unitInterval) : Plane D.A.radiusSq :=
  includePoint ⟨arc i t,D.arc_inside i t⟩

theorem quotient_eq (i j : I) (t u : unitInterval) :
    D.quotientArc i t = D.quotientArc j u ↔ arc i t = arc j u :=
  inside_eq (D.arc_inside i t)

def marked : MarkedArcs (infinity D.A.radiusSq) G D.quotientArc where
  simple := D.simple
  pt a := includePoint ⟨D.pt a,D.inside a⟩
  inj := fun a _ e => D.inj ((inside_eq (D.inside a)).mp e)
  finitePt a := fun h => (D.inside a).ne ((on_infinity _).mp h)
  start i := (inside_eq (D.arc_inside i 0)).mpr (D.start i)
  finish i := (inside_eq (D.arc_inside i 1)).mpr (D.finish i)
  cont i := open_embedding.continuous.comp ((D.cont i).subtype_mk _)
  embedded i := fun _ _ e => D.arc_injective i ((D.quotient_eq _ _ _ _).mp e)
  avoids i t h a e := D.avoids i t h a ((inside_eq (D.arc_inside i t)).mp e)
  finiteArc i t := fun h => (D.arc_inside i t).ne ((on_infinity _).mp h)
  support i := (D.A.line i).loop
  incident i t := by
    obtain ⟨l,e⟩ := D.onLine i t
    exact ⟨⟨(arc i t).1,abs_le.mp l.le⟩,(glue_eq _ _).mpr (.inl (Prod.ext rfl e))⟩
  horizon i := (D.A.line i).horizon
  meet i j ne := (D.A.line i).pair (D.A.cross i j ne)

theorem quotient_cross (i j : I) :
    D.Proper i j ↔ arcCross G D.quotientArc i j := by
  rw [D.proper_iff]
  simp only [arcCross,D.quotient_eq]

theorem quotient_total [Fintype I] (w : I → ℝ) :
    D.total w = arcTotal G D.quotientArc w := by
  simp only [total,arcTotal,D.quotient_cross]

end Drawing
end MRCN.Split.Pseudolinear.Disk

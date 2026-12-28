import MRCN.QuotientComplement
import MRCN.QuotientDrawing

/-! # The marked circle, its complement and the two sides at a terminal -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
namespace Antipodal
open Set
variable {R : ℝ}

abbrev Meridian (R : ℝ) := Icc (-Real.sqrt R) (Real.sqrt R)
def ends (s t : Meridian R) := s.val = -Real.sqrt R ∧ t.val = Real.sqrt R

def equator (p : 0 < R) : Quot (ends (R := R)) → Plane R :=
  Quot.lift (fun t => rim p t.val) (by
    intro s t h
    dsimp only
    rw [h.1,h.2]
    exact rim_ends p)

private theorem extreme (p : 0 < R) (t : Meridian R)
    (h : Real.sqrt (R-t.val^2) = 0) :
    t.val = Real.sqrt R ∨ t.val = -Real.sqrt R := by
  have b := pow_le_pow_left₀ (abs_nonneg t.val) (abs_le.mpr t.property) 2
  rw [sq_abs,Real.sq_sqrt p.le] at b
  have e := Real.sq_sqrt (sub_nonneg.mpr b)
  rw [h] at e
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Real.sq_sqrt p.le]; linarith)

theorem embedded_horizon (p : 0 < R) : Topology.IsClosedEmbedding (equator p) ∧
    range (equator p) = infinity R := by
  have cont : Continuous (equator p) :=
    continuous_quot_lift _ ((continuous_rim p).comp continuous_subtype_val)
  constructor
  · apply cont.isClosedEmbedding
    intro a b
    induction a using Quot.ind with
    | _ s =>
      induction b using Quot.ind with
      | _ t =>
        intro eq
        rcases (glue_eq (rimPoint p s) (rimPoint p t)).mp eq with e|⟨_,e⟩
        · rw [rim_val p (abs_le.mpr s.property),rim_val p (abs_le.mpr t.property)] at e
          exact congrArg (Quot.mk _) (Subtype.ext (congrArg Prod.snd e))
        rw [rim_val p (abs_le.mpr s.property),rim_val p (abs_le.mpr t.property)] at e
        have x : Real.sqrt (R-s.val^2) = -Real.sqrt (R-t.val^2) := congrArg Prod.fst e
        have y : s.val = -t.val := congrArg Prod.snd e
        rcases extreme p s (by linarith [Real.sqrt_nonneg (R-s.val^2),Real.sqrt_nonneg (R-t.val^2)]) with h|h
        · exact (Quot.sound (show ends t s from ⟨by linarith,h⟩)).symm
        · exact Quot.sound (show ends s t from ⟨h,by linarith⟩)
  · rw [← rim_image p]
    ext a
    constructor
    · rintro ⟨q,rfl⟩
      induction q using Quot.ind with
      | _ t => exact ⟨_,t.property,rfl⟩
    · rintro ⟨t,h,rfl⟩
      exact ⟨Quot.mk _ ⟨t,h⟩,rfl⟩

theorem affine_connected (p : 0 < R) : IsConnected (infinity R)ᶜ := by
  let o : OpenBall R := ⟨(0,0),by simpa [normSq] using p⟩
  rw [← affine_range]
  refine ⟨⟨_,o,rfl⟩,isPreconnected_of_forall (includePoint o) ?_⟩
  rintro _ ⟨a,rfl⟩
  have small (t : unitInterval) : normSq ((t:ℝ)*a.val.1,(t:ℝ)*a.val.2) < R := by
    have h : (t:ℝ)^2 ≤ 1 := by nlinarith [t.2.1,t.2.2]
    have u := mul_le_mul_of_nonneg_right h
      (show 0 ≤ normSq a.val from add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [one_mul] at u
    apply lt_of_le_of_lt _ a.property
    convert u using 1
    unfold normSq
    dsimp
    ring
  let f := fun t : unitInterval => (⟨((t:ℝ)*a.val.1,(t:ℝ)*a.val.2),small t⟩ : OpenBall R)
  have c : Continuous f := by unfold f; fun_prop
  refine ⟨range (includePoint ∘ f),Set.range_comp_subset_range _ _,
    ⟨0,congrArg includePoint (show f 0 = o from ?_)⟩,
    ⟨1,congrArg includePoint (show f 1 = a from ?_)⟩,
    isPreconnected_range (open_embedding.continuous.comp c)⟩
  · apply Subtype.ext; simp [f,o]
  · apply Subtype.ext; simp [f]

/-- x times the radial slack descends to the quotient. In the open
region x² > 0 its zero set is exactly the seam. -/
def side : Plane R → ℝ :=
  Quotient.lift (fun a : Ball R => a.val.1 * (R-normSq a.val)) (by
    intro a b e
    dsimp only
    rcases (glue_eq a b).mp (Quotient.sound e) with h|⟨w,h⟩
    · rw [h]
    · have v : normSq b.val = R := by simpa [normSq,h] using w
      rw [w,v,sub_self,mul_zero,mul_zero])

def patch (R : ℝ) := {q : Plane R | ∃ a : Ball R, glue a = q ∧ a.val.1 ≠ 0}

theorem continuous_side : Continuous (side (R := R)) := by
  unfold side
  exact Continuous.quotient_lift (by unfold normSq; fun_prop) _

theorem patch_mem (a : Ball R) : glue a ∈ patch R ↔ a.val.1 ≠ 0 := by
  constructor
  · rintro ⟨b,h,ne⟩
    rcases (glue_eq b a).mp h with e|⟨_,e⟩
    · rwa [e] at ne
    · simpa [e] using ne
  · exact fun h => ⟨a,rfl,h⟩

theorem open_patch (R : ℝ) : IsOpen (patch R) := by
  have quot : Topology.IsQuotientMap (glue (R := R)) := isQuotientMap_quotient_mk'
  rw [← quot.isOpen_preimage,show glue ⁻¹' patch R = {a : Ball R | a.val.1 ≠ 0} from
    Set.ext patch_mem]
  exact isOpen_ne_fun (by fun_prop) continuous_const

theorem side_zero {q : Plane R} (h : q ∈ patch R) : side q = 0 ↔ q ∈ infinity R := by
  obtain ⟨a,rfl,n⟩ := h
  rw [on_infinity]
  change a.val.1 * (R-normSq a.val) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right n,sub_eq_zero,eq_comm]

end Antipodal

open Antipodal
theorem Chord.seam_crossing {R : ℝ} (c : Chord R) :
    c.tip ∈ patch R ∧
    (∀ t : c.Span, -c.d < t.val → t.val < 0 → Antipodal.side (c.curve t) < 0) ∧
    (∀ t : c.Span, 0 < t.val → t.val < c.d → 0 < Antipodal.side (c.curve t)) := by
  refine ⟨(patch_mem _).mpr c.pos.ne',fun t l u => ?_,fun t l u => ?_⟩
  · exact mul_neg_of_neg_of_pos u (sub_pos.mpr
      (c.inside _ (abs_lt.mpr ⟨l,u.trans c.pos⟩)))
  · exact mul_pos l (sub_pos.mpr
      (c.inside _ (abs_lt.mpr ⟨(neg_neg_of_pos c.pos).trans l,u⟩)))

end MRCN.Split.Pseudolinear.Disk

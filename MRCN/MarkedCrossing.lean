import MRCN.QuotientSeam

/-! # Local changes of side at the marked and affine meetings -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Antipodal Set

/-- A local defining function for A takes both signs on B in every
neighborhood of the meeting. -/
def Switch {Q : Type} [TopologicalSpace Q] (A B : Set Q) : Prop :=
  ∃ p ∈ A ∩ B, ∃ U : Set Q, IsOpen U ∧ p ∈ U ∧ ∃ f : C(Q, ℝ),
    (∀ q ∈ U, f q = 0 ↔ q ∈ A) ∧
    ∀ V : Set Q, IsOpen V → p ∈ V →
      (∃ q ∈ V ∩ B, f q < 0) ∧ (∃ q ∈ V ∩ B, 0 < f q)

namespace Chord
variable {R : ℝ} (c : Chord R)

private theorem nearby {V : Set (Plane R)} (op : IsOpen V) {a : c.Span}
    (h : c.curve a ∈ V) :
    ∃ l u : ℝ, l < a.val ∧ a.val < u ∧
      ∀ b : c.Span, l < b.val → b.val < u → c.curve b ∈ V := by
  obtain ⟨W,w,eq⟩ := isOpen_induced_iff.mp (op.preimage c.continuous_curve)
  have m : a.val ∈ W := (show a ∈ Subtype.val ⁻¹' W by rw [eq]; exact h)
  obtain ⟨l,u,⟨la,au⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (w.mem_nhds m)
  refine ⟨l,u,la,au,fun b x y => ?_⟩
  change b ∈ c.curve ⁻¹' V
  rw [← eq]
  exact sub ⟨x,y⟩

theorem switches_horizon : Switch (infinity R) c.loop := by
  obtain ⟨inU,neg,pos⟩ := c.seam_crossing
  refine ⟨c.tip,⟨c.tip_mem.2,c.tip_mem.1⟩,patch R,open_patch R,inU,
    ⟨Antipodal.side,continuous_side⟩,fun _ h => side_zero h,fun V op hit => ?_⟩
  obtain ⟨l,u,lo,hi,w⟩ := c.nearby op (c.end_eq.symm ▸ hit : c.curve c.leftEnd ∈ V)
  obtain ⟨a,b,al,bu,z⟩ := c.nearby op (show c.curve c.rightEnd ∈ V from hit)
  obtain ⟨x,hx,xu⟩ := exists_between (lt_min hi (neg_neg_of_pos c.pos))
  obtain ⟨y,hy,yu⟩ := exists_between (max_lt al c.pos)
  have xn := (lt_min_iff.mp xu).2
  have yp := (max_lt_iff.mp hy).2
  let s : c.Span := ⟨x,hx.le,(xn.trans c.pos).le⟩
  let t : c.Span := ⟨y,((neg_neg_of_pos c.pos).trans yp).le,yu.le⟩
  exact ⟨⟨_,⟨w s (lo.trans hx) (lt_min_iff.mp xu).1,⟨s,rfl⟩⟩,neg s hx xn⟩,
    ⟨_,⟨z t (max_lt_iff.mp hy).1 (yu.trans bu),⟨t,rfl⟩⟩,pos t yp yu⟩⟩

private def offset (s : ℝ) (a : Ball R) :=
  s * (a.val.2 - c.fn a.val.1) * (R-normSq a.val)

def signed (s : ℝ) : C(Plane R, ℝ) := by
  have well (a b : Ball R) (h : glue a = glue b) : c.offset s a = c.offset s b := by
    rcases (glue_eq _ _).mp h with e|⟨r,e⟩
    · rw [Subtype.ext e]
    have u : normSq b.val = R := by simpa [normSq,e] using r
    simp [offset,r,u]
  have cont : Continuous (c.offset s) := by unfold offset normSq; fun_prop
  exact ⟨Quotient.lift _ (fun a b e => well a b (Quotient.sound e)),cont.quotient_lift _⟩

private theorem signed_zero {s : ℝ} (ne : s ≠ 0) (q : Plane R) (h : q ∈ (infinity R)ᶜ) :
    c.signed s q = 0 ↔ q ∈ c.loop := by
  induction q using Quotient.inductionOn with
  | _ a =>
    have b : R - normSq a.val ≠ 0 := sub_ne_zero.mpr
      (Ne.symm (mt (on_infinity a).mpr h))
    change s * (a.val.2 - c.fn a.val.1) * (R-normSq a.val) = 0 ↔ glue a ∈ c.loop
    rw [c.glue_mem,mul_eq_zero,or_iff_left b,mul_eq_zero,or_iff_right ne,sub_eq_zero,eq_comm]

theorem switches {d : Chord R} (cross : CrossOnce c d) : Switch c.loop d.loop := by
  obtain ⟨z,s,l,u,e,a⟩ := cross
  let t : d.Span := ⟨z,abs_le.mp u.le⟩
  have m : d.curve t ∈ c.loop := (c.glue_mem _).mpr e.meet
  have op : IsOpen (infinity R)ᶜ := by rw [← affine_range]; exact open_embedding.isOpen_range
  have off : d.curve t ∈ (infinity R)ᶜ := mt (on_infinity _).mp (d.inside z u).ne
  refine ⟨_,⟨m,t,rfl⟩,_,op,off,c.signed s,c.signed_zero (left_ne_zero_of_mul a.ne'),
    fun V v h => ?_⟩
  obtain ⟨i,j,lo,hi,w⟩ := d.nearby v h
  obtain ⟨p,q⟩ := abs_lt.mp u
  obtain ⟨x,hx,xz⟩ := exists_between (max_lt lo p)
  obtain ⟨y,zy,hy⟩ := exists_between (lt_min hi q)
  have xl := (max_lt_iff.mp hx).2
  have yu := (lt_min_iff.mp hy).2
  let b : d.Span := ⟨x,xl.le,(xz.trans q).le⟩
  let f : d.Span := ⟨y,(p.trans zy).le,yu.le⟩
  refine ⟨⟨_,⟨w b (max_lt_iff.mp hx).1 (xz.trans hi),⟨b,rfl⟩⟩,?_⟩,
    ⟨_,⟨w f (lo.trans zy) (lt_min_iff.mp hy).1,⟨f,rfl⟩⟩,?_⟩⟩
  · exact mul_neg_of_neg_of_pos (e.left x xz) (sub_pos.mpr
      (d.inside x (abs_lt.mpr ⟨xl,xz.trans q⟩)))
  · exact mul_pos (e.right y zy) (sub_pos.mpr
      (d.inside y (abs_lt.mpr ⟨p.trans zy,yu⟩)))

end Chord
end MRCN.Split.Pseudolinear.Disk

import MRCN.QuotientHorizon

/-! # Vertical escape from a chord to the punctured horizon -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Chord
open Antipodal Set
variable {R : ℝ} (c : Chord R)

theorem glue_mem (a : Ball R) : glue a ∈ c.loop ↔ c.fn a.val.1 = a.val.2 := by
  constructor
  · rintro ⟨x,h⟩
    rcases (glue_eq (c.graph x) a).mp h with e|⟨b,e⟩
    · rw [← e]; rfl
    · have eq : a.val = -(c.graph x).val := by rw [e,neg_neg]
      rw [eq]
      change c.fn (-(x:ℝ)) = -c.fn x
      rcases (c.on_circle x).mp b with l|r
      · rw [l,neg_neg,c.antipodal,neg_neg]
      · rw [r,c.antipodal]
  · intro e
    have h : |a.val.1| ≤ c.d := by
      by_contra! bad
      have o := c.outside _ bad
      rw [e] at o
      exact o.not_ge a.property
    exact ⟨⟨_,abs_le.mp h⟩,(glue_eq _ _).mpr (.inl (Prod.ext rfl e))⟩

private theorem escape {x y : ℝ} (h : x^2+y^2 ≤ R) (ne : c.fn x ≠ y) :
    ∃ z, x^2+z^2 = R ∧ ∀ t ∈ uIcc y z, x^2+t^2 ≤ R ∧ c.fn x ≠ t := by
  let r := Real.sqrt (R-x^2)
  have h' : y^2 ≤ R-x^2 := by linarith
  have b : |y| ≤ r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h'
  have eq : r^2 = R-x^2 := Real.sq_sqrt ((sq_nonneg y).trans h')
  have bound (t) (l : -r ≤ t) (u : t ≤ r) : x^2+t^2 ≤ R := by
    have e := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ⟨l,u⟩) 2
    rw [sq_abs,eq] at e
    linarith
  obtain ⟨l,u⟩ := abs_le.mp b
  rcases ne.lt_or_gt with a|a
  · refine ⟨r,by linarith,fun t ht => ?_⟩
    rw [uIcc_of_le u] at ht
    exact ⟨bound _ (l.trans ht.1) ht.2,(a.trans_le ht.1).ne⟩
  · refine ⟨-r,by rw [neg_sq]; linarith,fun t ht => ?_⟩
    rw [uIcc_of_ge l] at ht
    exact ⟨bound _ ht.1 (ht.2.trans u),(ht.2.trans_lt a).ne'⟩

theorem nonseparating (p : 0 < R) : IsConnected c.loopᶜ := by
  have base := punctured p c
  have sub : infinity R \ {c.tip} ⊆ c.loopᶜ := by
    intro q h m
    exact h.2 (c.horizon.unique ⟨m,h.1⟩ c.tip_mem)
  obtain ⟨o,ho⟩ := base.nonempty
  refine ⟨⟨o,sub ho⟩,isPreconnected_of_forall o ?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | _ a =>
    intro off
    have ne : c.fn a.val.1 ≠ a.val.2 := mt (c.glue_mem a).mpr off
    obtain ⟨z,e,w⟩ := c.escape a.property ne
    let J := uIcc a.val.2 z
    let point : J → Ball R := fun t => ⟨(a.val.1,t),(w t t.property).1⟩
    let path := fun t => glue (point t)
    have cont : Continuous path := continuous_glue.comp (by unfold point; fun_prop)
    letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
    have clear : range path ⊆ c.loopᶜ := by
      rintro _ ⟨t,rfl⟩
      exact mt (c.glue_mem (point t)).mp (w t t.property).2
    let endPt : J := ⟨z,right_mem_uIcc⟩
    have hit : path endPt ∈ range path := ⟨_,rfl⟩
    have join : path endPt ∈ infinity R \ {c.tip} := by
      refine ⟨(on_infinity _).mpr e,?_⟩
      intro eq
      exact clear hit ((show path endPt = c.tip from eq).symm ▸ c.tip_mem.1)
    exact ⟨_,union_subset sub clear,.inl ho,.inr ⟨⟨_,left_mem_uIcc⟩,rfl⟩,
      IsPreconnected.union _ join hit base.isPreconnected (isPreconnected_range cont)⟩

end MRCN.Split.Pseudolinear.Disk.Chord

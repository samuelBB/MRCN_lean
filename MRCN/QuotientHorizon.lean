import MRCN.QuotientChord

/-! # The marked line as a semicircle with its endpoints identified -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Antipodal
open Set
variable {R : ℝ}

private theorem coord_bound (x y : ℝ) (h : x^2 + y^2 ≤ R) :
    |y| ≤ Real.sqrt R := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

private def clampY (R t : ℝ) := min (Real.sqrt R) (max (-Real.sqrt R) t)

private theorem rim_norm (y : ℝ) (hy : |y| ≤ Real.sqrt R) (p : 0 < R) :
    normSq (Real.sqrt (R-y^2),y) = R := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs,Real.sq_sqrt p.le] at h
  change (Real.sqrt (R-y^2))^2 + y^2 = R
  rw [Real.sq_sqrt (sub_nonneg.mpr h),sub_add_cancel]

def rimPoint (p : 0 < R) (t : ℝ) : Ball R :=
  ⟨(Real.sqrt (R-(clampY R t)^2),clampY R t),
    (rim_norm _ (abs_le.mpr ⟨le_min (neg_le_self (Real.sqrt_nonneg _)) (le_max_left _ _),
      min_le_left _ _⟩) p).le⟩

def rim (p : 0 < R) (t : ℝ) := glue (rimPoint p t)

theorem continuous_rim (p : 0 < R) : Continuous (rim p) := by
  apply continuous_glue.comp
  unfold rimPoint clampY
  fun_prop

theorem rim_val (p : 0 < R) {t : ℝ} (h : |t| ≤ Real.sqrt R) :
    (rimPoint p t).val = (Real.sqrt (R-t^2),t) := by
  simp [rimPoint,clampY,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

theorem rim_hit (p : 0 < R) (a : Ball R) (b : normSq a.val = R) (l : 0 ≤ a.val.1) :
    rim p a.val.2 = glue a := by
  apply (glue_eq _ _).mpr
  left
  rw [rim_val p (coord_bound _ _ b.le)]
  have e : R - a.val.2^2 = a.val.1^2 := by unfold normSq at b; linarith
  rw [e,Real.sqrt_sq l]

theorem rim_image (p : 0 < R) :
    rim p '' Icc (-Real.sqrt R) (Real.sqrt R) = infinity R := by
  ext q
  constructor
  · rintro ⟨t,h,rfl⟩
    apply (on_infinity _).mpr
    rw [rim_val p (abs_le.mpr h)]
    exact rim_norm _ (abs_le.mpr h) p
  rintro ⟨a,b,rfl⟩
  change normSq a.val = R at b
  rcases le_total 0 a.val.1 with h|h
  · exact ⟨_,abs_le.mp (coord_bound _ _ b.le),rim_hit p a b h⟩
  have nb : normSq (-a.val) = R := by simpa [normSq] using b
  let c : Ball R := ⟨-a.val,nb.le⟩
  refine ⟨c.val.2,abs_le.mp (coord_bound _ _ nb.le),(rim_hit p c nb (neg_nonneg.mpr h)).trans ?_⟩
  exact (glue_eq _ _).mpr (.inr ⟨nb,rfl⟩)

theorem rim_ends (p : 0 < R) : rim p (-Real.sqrt R) = rim p (Real.sqrt R) := by
  have h := (abs_of_nonneg (Real.sqrt_nonneg R)).le
  have n : |-Real.sqrt R| ≤ Real.sqrt R := by rwa [abs_neg]
  apply (glue_eq _ _).mpr
  right
  rw [rim_val p n,rim_val p h]
  exact ⟨rim_norm _ n p,by simp [Real.sq_sqrt p.le]⟩

theorem punctured (p : 0 < R) (c : Chord R) :
    IsConnected (infinity R \ {c.tip}) := by
  let r := Real.sqrt R
  let a := c.height
  have w : a^2 < R := by
    dsimp [a,Chord.height]
    nlinarith [c.boundary,sq_pos_of_pos c.pos]
  have u : |a| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) w
  obtain ⟨lo,hi⟩ := abs_lt.mp u
  have only (t) (h : |t| ≤ r) : rim p t = c.tip ↔ t = a := by
    constructor
    · intro e
      rcases (glue_eq (rimPoint p t) (c.graph c.rightEnd)).mp e with eq|⟨_,eq⟩
      · rw [rim_val p h] at eq
        exact congrArg Prod.snd eq
      · rw [rim_val p h] at eq
        have k : Real.sqrt (R-t^2) = -c.d := congrArg Prod.fst eq
        linarith [Real.sqrt_nonneg (R-t^2),c.pos]
    · rintro rfl
      exact rim_hit p (c.graph c.rightEnd) c.boundary c.pos.le
  have eq : infinity R \ {c.tip} = rim p '' Ico (-r) a ∪ rim p '' Ioc a r := by
    rw [← rim_image p]
    ext q
    constructor
    · rintro ⟨⟨t,h,rfl⟩,ne⟩
      rcases Ne.lt_or_gt (mt (only t (abs_le.mpr h)).mpr ne) with l|l
      · exact .inl ⟨t,⟨h.1,l⟩,rfl⟩
      · exact .inr ⟨t,⟨l,h.2⟩,rfl⟩
    · rintro (⟨t,h,rfl⟩|⟨t,h,rfl⟩)
      · have b : t ∈ Icc (-r) r := ⟨h.1,(h.2.trans hi).le⟩
        exact ⟨⟨t,b,rfl⟩,mt (only t (abs_le.mpr b)).mp h.2.ne⟩
      · have b : t ∈ Icc (-r) r := ⟨(lo.trans h.1).le,h.2⟩
        exact ⟨⟨t,b,rfl⟩,mt (only t (abs_le.mpr b)).mp h.1.ne'⟩
  rw [eq]
  have l : rim p (-r) ∈ rim p '' Ico (-r) a := ⟨_,⟨le_rfl,lo⟩,rfl⟩
  have h : rim p (-r) ∈ rim p '' Ioc a r := ⟨_,⟨hi,le_rfl⟩,(rim_ends p).symm⟩
  exact ⟨⟨_,.inl l⟩,IsPreconnected.union _ l h
    (isPreconnected_Ico.image _ (continuous_rim p).continuousOn)
    (isPreconnected_Ioc.image _ (continuous_rim p).continuousOn)⟩

end MRCN.Split.Pseudolinear.Disk.Antipodal

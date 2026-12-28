import MRCN.DiskQuotient

/-! # The sphere model of the marked projective plane
For positive R the sphere has radius √R. Selecting an upper hemisphere
representative is continuous after gluing the boundary of the disk.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk.Antipodal

abbrev Sphere (R : ℝ) := {u : Pt × ℝ // normSq u.1 + u.2^2 = R}
variable {R : ℝ}
def opposite (a b : Sphere R) := a.val = -b.val
abbrev RP2 (R : ℝ) := Quot (opposite (R := R))

def upper (p : Ball R) : Sphere R :=
  ⟨(p.val,Real.sqrt (R-normSq p.val)),by
    dsimp
    rw [Real.sq_sqrt (sub_nonneg.mpr p.property)]
    ring⟩

private theorem upper_well (p q : Ball R) (e : glue p = glue q) :
    Quot.mk opposite (upper p) = Quot.mk opposite (upper q) := by
  rcases (glue_eq p q).mp e with h|⟨r,h⟩
  · rw [Subtype.ext h]
  have u : normSq q.val = R := by simpa [normSq,h] using r
  apply Quot.sound
  unfold opposite upper
  dsimp
  rw [r,u,h]
  simp

def liftSphere : Plane R → RP2 R :=
  Quotient.lift (fun p => Quot.mk opposite (upper p))
    (fun p q e => upper_well p q (Quotient.sound e))

private theorem slack (a : Sphere R) : R - normSq a.val.1 = a.val.2^2 := by
  linarith [a.property]

private def front (a : Sphere R) : Ball R :=
  ⟨a.val.1,sub_nonneg.mp ((slack a).symm ▸ sq_nonneg a.val.2)⟩

private def back (a : Sphere R) : Ball R :=
  ⟨-a.val.1,by simpa [normSq] using (show normSq a.val.1 ≤ R from (front a).property)⟩

def foldSphere (a : Sphere R) := if 0 ≤ a.val.2 then glue (front a) else glue (back a)

private theorem at_zero (a : Sphere R) (h : 0 = a.val.2) : glue (front a) = glue (back a) := by
  apply (glue_eq _ _).mpr
  have e := slack a
  rw [← h] at e
  exact .inr ⟨show normSq a.val.1 = R by linarith,by simp [front,back]⟩

private theorem fold_well (a b : Sphere R) (h : opposite a b) : foldSphere a = foldSphere b := by
  have z : a.val.2 = -b.val.2 := congrArg Prod.snd h
  have f : front a = back b := Subtype.ext (congrArg Prod.fst h)
  have g : back a = front b := Subtype.ext (by simp [back,front,show a.val = -b.val from h])
  unfold foldSphere
  rw [z,f,g]
  rcases lt_trichotomy 0 b.val.2 with l|e|r
  · rw [if_neg (neg_neg_of_pos l).not_ge,if_pos l.le]
  · rw [← e,neg_zero,if_pos le_rfl,if_pos le_rfl]
    exact (at_zero b e).symm
  · rw [if_pos (neg_nonneg.mpr r.le),if_neg r.not_ge]

def project : RP2 R → Plane R := Quot.lift foldSphere fold_well

def sphereHomeo (R : ℝ) : Plane R ≃ₜ RP2 R where
  toFun := liftSphere
  invFun := project
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      change foldSphere (upper a) = glue a
      rw [foldSphere,if_pos (show 0 ≤ (upper a).val.2 from Real.sqrt_nonneg _)]
      rfl
  right_inv q := by
    induction q using Quot.ind with
    | _ a =>
      change liftSphere (foldSphere a) = Quot.mk opposite a
      unfold foldSphere
      split
      next h =>
        have e : upper (front a) = a := by
          apply Subtype.ext
          simp [upper,front,slack,Real.sqrt_sq h]
        exact congrArg (Quot.mk opposite) e
      next h =>
        change Quot.mk opposite (upper (back a)) = _
        apply Quot.sound
        have e : normSq (-a.val.1) = normSq a.val.1 := by simp [normSq]
        unfold opposite upper back
        dsimp
        rw [e,slack,Real.sqrt_sq_eq_abs,abs_of_neg (not_le.mp h)]
        rfl
  continuous_toFun := by
    have c : Continuous (upper (R := R)) := by unfold upper normSq; fun_prop
    exact (continuous_quot_mk.comp c).quotient_lift _
  continuous_invFun := by
    have f : Continuous (front (R := R)) := by unfold front; fun_prop
    have g : Continuous (back (R := R)) := by unfold back; fun_prop
    exact continuous_quot_lift _ ((continuous_glue.comp f).if_le
      (continuous_glue.comp g) continuous_const (by fun_prop) at_zero)

theorem equator_iff (a : Sphere R) :
    (sphereHomeo R).symm (Quot.mk opposite a) ∈ infinity R ↔ a.val.2 = 0 := by
  change foldSphere a ∈ infinity R ↔ _
  have e : normSq a.val.1 = R ↔ a.val.2 = 0 := by
    rw [← sub_eq_zero,← neg_sub,neg_eq_zero,slack,sq_eq_zero_iff]
  unfold foldSphere
  split
  · exact (on_infinity _).trans e
  · rw [on_infinity]
    simpa [back,normSq] using e

end MRCN.Split.Pseudolinear.Disk.Antipodal

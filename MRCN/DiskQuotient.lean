import MRCN.DiskDrawing

/-! # The closed disk with antipodal boundary identification
Five continuous invariants separate the classes, giving Hausdorffness
without an appeal to the classification of surfaces.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
namespace Antipodal

def normSq (p : Pt) := p.1^2 + p.2^2
abbrev Ball (R : ℝ) := {p : Pt // normSq p ≤ R}
variable {R : ℝ}

private def code (p : Ball R) : Pt × ℝ × Pt :=
  ((p.val.1^2,p.val.2^2),p.val.1*p.val.2,
    (R-normSq p.val)*p.val.1,(R-normSq p.val)*p.val.2)

abbrev Plane (R : ℝ) := Quotient (Setoid.ker (code (R := R)))

def glue : Ball R → Plane R := Quotient.mk _

theorem continuous_glue : Continuous (glue (R := R)) := continuous_quotient_mk'

private theorem signs {a b c d : ℝ} (x : a^2 = c^2) (y : b^2 = d^2)
    (z : a*b = c*d) : (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp x with rfl|rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with rfl|rfl
  · exact .inl ⟨rfl,rfl⟩
  · have h : a*d = 0 := by linarith
    rcases mul_eq_zero.mp h with h|h <;> simp [h]
  · have h : c*b = 0 := by linarith
    rcases mul_eq_zero.mp h with h|h <;> simp [h]
  · exact .inr ⟨rfl,rfl⟩

theorem glue_eq (p q : Ball R) :
    glue p = glue q ↔ p.val = q.val ∨ (normSq p.val = R ∧ p.val = -q.val) := by
  constructor
  · intro eq
    have h : code p = code q := Quotient.exact eq
    simp only [code,Prod.mk.injEq] at h
    have r : normSq p.val = normSq q.val := by rw [normSq,normSq,h.1.1,h.1.2]
    by_cases b : normSq p.val = R
    · rcases signs h.1.1 h.1.2 h.2.1 with e|e
      · exact .inl (Prod.ext e.1 e.2)
      · exact .inr ⟨b,Prod.ext e.1 e.2⟩
    have w := h.2.2
    rw [← r] at w
    have ne := sub_ne_zero.mpr (Ne.symm b)
    exact .inl (Prod.ext (mul_left_cancel₀ ne w.1) (mul_left_cancel₀ ne w.2))
  · rintro (eq|⟨b,eq⟩)
    · exact congrArg glue (Subtype.ext eq)
    apply Quotient.sound
    change code p = code q
    have c : normSq q.val = R := by simpa [normSq,eq] using b
    simp [code,c,eq,show normSq (-q.val) = R by simpa [normSq] using c]

/-- The five disk invariants descend to continuous separating coordinates. -/
theorem plane_coordinates (R : ℝ) :
    ∃ f : Plane R → Pt × ℝ × Pt, Continuous f ∧ Function.Injective f := by
  let f : Plane R → Pt × ℝ × Pt := Quotient.lift code (fun _ _ h => h)
  have c : Continuous (code (R := R)) := by unfold code normSq; fun_prop
  have cont : Continuous f := c.quotient_lift _
  refine ⟨f,cont,?_⟩
  intro p q
  induction p using Quotient.inductionOn with
  | _ a =>
    induction q using Quotient.inductionOn with
    | _ b => exact fun h => Quotient.sound h

instance planeT2 (R : ℝ) : T2Space (Plane R) := by
  obtain ⟨_,c,h⟩ := plane_coordinates R
  exact T2Space.of_injective_continuous h c

instance ballCompact (R : ℝ) : CompactSpace (Ball R) := by
  apply isCompact_iff_compactSpace.mp
  have c : Continuous normSq := by unfold normSq; fun_prop
  have bound (a b : ℝ) (h : a^2+b^2 ≤ R) : a ∈ Set.Icc (-(R+1)) (R+1) := by
    constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg b]
  have box : IsCompact (Set.Icc (-(R+1)) (R+1)) := isCompact_Icc
  refine (box.prod box).of_isClosed_subset
    (isClosed_le c continuous_const) ?_
  intro p hp
  change normSq p ≤ R at hp
  exact ⟨bound _ _ hp,bound p.2 p.1 (by rw [add_comm]; exact hp)⟩

def infinity (R : ℝ) : Set (Plane R) := glue '' {p : Ball R | normSq p.val = R}

theorem on_infinity (p : Ball R) : glue p ∈ infinity R ↔ normSq p.val = R := by
  constructor
  · rintro ⟨q,b,e⟩
    change normSq q.val = R at b
    rcases (glue_eq q p).mp e with h|⟨_,h⟩
    · exact h ▸ b
    · simpa [normSq,h] using b
  · exact fun h => ⟨p,h,rfl⟩

theorem inside_eq {p q : Ball R} (a : normSq p.val < R) :
    glue p = glue q ↔ p.val = q.val := by
  rw [glue_eq,or_iff_left (fun h => a.ne h.1)]

end Antipodal
end MRCN.Split.Pseudolinear.Disk

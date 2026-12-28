import MRCN.CrossChart

/-! # Antipodal tails for a finite wiring diagram

Keep the strip [-B,B] fixed. On each side freeze the height at the near
endpoint and subtract an increasing fraction of the height at the opposite
end. The two height differences have opposite signs, so this increases
separation. After one unit the heights are constant and opposite.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk

/-- Strict sign change with a single meeting. The multiplier allows
either orientation of the pair. -/
structure Exchange (f g : C(ℝ, ℝ)) (z s : ℝ) : Prop where
  meet : f z = g z
  left : ∀ x, x < z → s * (g x - f x) < 0
  right : ∀ x, z < x → 0 < s * (g x - f x)

variable {f g : C(ℝ, ℝ)} {B z s : ℝ}

theorem Exchange.unique (h : Exchange f g z s) {x : ℝ} (e : f x = g x) : x = z := by
  rcases lt_trichotomy x z with l|r|u
  · have := h.left x l
    rw [e,sub_self,mul_zero] at this
    exact (lt_irrefl _ this).elim
  · exact r
  · have := h.right x u
    rw [e,sub_self,mul_zero] at this
    exact (lt_irrefl _ this).elim

theorem exchange_of_cross (e : f z = g z)
    (h : ∀ x, x ≠ z → 0 < s * (x-z) * (g x - f x)) : Exchange f g z s := by
  have step (x : ℝ) (ne : x ≠ z) : 0 < s * (g x - f x) * (x-z) := by
    rw [mul_right_comm]
    exact h x ne
  exact ⟨e,fun x l => neg_of_mul_pos_left (step x l.ne) (sub_nonpos.mpr l.le),
    fun x u => pos_of_mul_pos_left (step x u.ne') (sub_nonneg.mpr u.le)⟩

private def ramp (x : ℝ) := min 1 (max 0 x)

def extend (B : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => f (min B (max (-B) x)) - ramp (-B-x) * f B - ramp (x-B) * f (-B),
    by unfold ramp; fun_prop⟩

theorem fixed_strip (f : C(ℝ, ℝ)) {x : ℝ} (l : -B ≤ x) (u : x ≤ B) :
    extend B f x = f x := by
  simp [extend,ramp,max_eq_right l,min_eq_right u,max_eq_left (sub_nonpos.mpr l),
    max_eq_left (sub_nonpos.mpr u)]

private theorem low (f : C(ℝ, ℝ)) {x : ℝ} (b : 0 < B) (l : x ≤ -B) :
    extend B f x = f (-B) - ramp (-B-x) * f B := by
  have u : -B ≤ B := by linarith
  simp only [extend,ContinuousMap.coe_mk,max_eq_left l,min_eq_right u]
  have : ramp (x-B) = 0 := by simp [ramp,max_eq_left (sub_nonpos.mpr (l.trans u))]
  rw [this,zero_mul,sub_zero]

private theorem high (f : C(ℝ, ℝ)) {x : ℝ} (b : 0 < B) (u : B ≤ x) :
    extend B f x = f B - ramp (x-B) * f (-B) := by
  have l : -B ≤ x := by linarith
  simp only [extend,ContinuousMap.coe_mk,max_eq_right l,min_eq_left u]
  have : ramp (-B-x) = 0 := by simp [ramp,max_eq_left (sub_nonpos.mpr l)]
  rw [this,zero_mul,sub_zero]

theorem tails (f : C(ℝ, ℝ)) (b : 0 < B) {x : ℝ} (hx : B+1 ≤ x) :
    extend B f x = f B - f (-B) ∧ extend B f (-x) = -(f B - f (-B)) := by
  have one {y : ℝ} (hy : 1 ≤ y) : ramp y = 1 := min_eq_left (hy.trans (le_max_right _ _))
  rw [high f b (by linarith : B ≤ x),low f b (by linarith : -x ≤ -B),
    one (by linarith : 1 ≤ x-B),one (by linarith : 1 ≤ -B - -x)]
  constructor <;> ring

theorem Exchange.extend_strip (h : Exchange f g z s) (l : -B < z) (u : z < B) :
    Exchange (extend B f) (extend B g) z s := by
  have b : 0 < B := by linarith
  have nn (t : ℝ) : 0 ≤ ramp t := le_min zero_le_one (le_max_left _ _)
  constructor
  · rw [fixed_strip f l.le u.le,fixed_strip g l.le u.le,h.meet]
  · intro x hx
    rcases le_total (-B) x with a|a
    · rw [fixed_strip f a (hx.trans u).le,fixed_strip g a (hx.trans u).le]
      exact h.left x hx
    rw [low f b a,low g b a]
    linear_combination (h.left _ l) +
      (mul_nonneg (nn (-B-x)) (h.right _ u).le)
  · intro x hx
    rcases le_total x B with a|a
    · rw [fixed_strip f (l.trans hx).le a,fixed_strip g (l.trans hx).le a]
      exact h.right x hx
    rw [high f b a,high g b a]
    linear_combination (h.right _ u) +
      (mul_nonpos_of_nonneg_of_nonpos (nn (x-B)) (h.left _ l).le)

end MRCN.Split.Pseudolinear.Disk

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue

/-! # Turning along an edge that stays in a half-plane
The imaginary part of a continuous logarithm moves in the direction of the
cross product of the two ends.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Complex Finset
local notation "J" => unitInterval

/-- The planar cross product. -/
def wedge (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private theorem same_branch {h : J → ℂ} (ch : Continuous h) (e : ∀ a b, exp (h a - h b) = 1)
    (a b : J) : (h a).im = (h b).im := by
  by_contra ne
  wlog lt : (h b).im < (h a).im generalizing a b
  · exact this b a (Ne.symm ne) (lt_of_le_of_ne (not_lt.mp lt) ne)
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (e a b)
  have im : (h a).im - (h b).im = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have np : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := by
      by_contra c
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp c) Real.two_pi_pos.le
      linarith
    exact_mod_cast this
  have big : (h b).im + Real.pi ∈ Set.Icc (h b).im (h a).im := by
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨c, hc⟩ := intermediate_value_univ b a (continuous_im.comp ch) big
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp (e c b)
  have im' : (h c).im - (h b).im = m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  have hc' : (h c).im = (h b).im + Real.pi := hc
  have : (2 * m : ℝ) = 1 := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    linarith
  have : (2 * m : ℤ) = 1 := by exact_mod_cast this
  omega

/-- Along an edge that stays in an open half-plane, the logarithm turns in
the direction of the cross product of the two ends. -/
theorem turns_with {g l : J → ℂ} (cg : Continuous g) (cl : Continuous l) {K u : ℂ}
    (he : ∀ t, exp (l t) * K = g t) (half : ∀ t, 0 < (g t * (starRingEnd ℂ) u).re)
    {a b : J} (w : 0 < wedge (g a) (g b)) : (l a).im < (l b).im := by
  let v t := g t * (starRingEnd ℂ) u
  have nz t : v t ≠ 0 := fun z => by have := half t; rw [show g t * _ = 0 from z] at this; simp at this
  have hu : u ≠ 0 := by rintro rfl; exact nz a (by simp [v])
  have hK : K ≠ 0 := by rintro rfl; exact nz a (by simp [v, ← he a])
  have cv : Continuous fun t => log (v t) :=
    (cg.mul continuous_const).clog fun t => Or.inl (half t)
  have br := same_branch (cl.sub cv) (fun s t => by
    have k (r : J) : exp (l r - log (v r)) = (K * (starRingEnd ℂ) u)⁻¹ := by
      have hr := nz r
      rw [exp_sub, exp_log hr, eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff (exp_ne_zero _)]
      simp only [v, ← he r]
      ring
    rw [exp_sub]
    change exp (l s - log (v s)) / exp (l t - log (v t)) = 1
    rw [k, k, div_self]
    exact inv_ne_zero (mul_ne_zero hK ((map_ne_zero _).mpr hu))) a b
  have br' : (l a).im - arg (v a) = (l b).im - arg (v b) := by
    simpa [log_im] using br
  have ba := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (half a)))
  have bb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (half b)))
  have s : 0 < Real.sin (arg (v b) - arg (v a)) := by
    have na := norm_pos_iff.mpr (nz a)
    have nb := norm_pos_iff.mpr (nz b)
    have q : ‖v a‖ * ‖v b‖ * Real.sin (arg (v b) - arg (v a)) = normSq u * wedge (g a) (g b) := by
      rw [Real.sin_sub]
      have h1 := norm_mul_cos_arg (v a)
      have h2 := norm_mul_sin_arg (v a)
      have h3 := norm_mul_cos_arg (v b)
      have h4 := norm_mul_sin_arg (v b)
      calc _ = (‖v a‖ * Real.cos (arg (v a))) * (‖v b‖ * Real.sin (arg (v b))) -
              (‖v a‖ * Real.sin (arg (v a))) * (‖v b‖ * Real.cos (arg (v b))) := by ring
        _ = _ := by
          rw [h1, h2, h3, h4]
          simp only [v, wedge, normSq_apply, mul_re, mul_im, conj_re, conj_im]
          ring
    have := mul_pos (normSq_pos.mpr hu) w
    rw [← q] at this
    exact pos_of_mul_pos_right this (mul_pos na nb).le
  have : 0 < arg (v b) - arg (v a) := by
    by_contra c
    exact absurd s (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp c) (by linarith)))
  linarith

end MRCN.Split.Pseudolinear.Disk

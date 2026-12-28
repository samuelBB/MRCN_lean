import MRCN.CrossingLog
import MRCN.CrossingTurn

/-! # Two paths across a disk with separated ends meet
If the paths missed each other, the argument of their difference would
increase strictly around the boundary of the square.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace MRCN.Split.Pseudolinear.Disk
open Complex Finset
local notation "J" => unitInterval

private theorem inner_lt {R : ℝ} {x q : ℂ} (hx : normSq x ≤ R) (hq : normSq q = R) (ne : x ≠ q) :
    x.re * q.re + x.im * q.im < R := by
  have : 0 < normSq (x - q) := normSq_pos.mpr (sub_ne_zero.mpr ne)
  rw [normSq_apply] at *
  simp only [sub_re, sub_im] at this
  nlinarith

/-- Paths in a closed disk meet when the ends of the second are on the circle,
on different sides of the diameter through the ends of the first. -/
theorem paths_meet {R : ℝ} (c e : C(J, ℂ)) {p : ℂ} (c0 : c 0 = -p) (c1 : c 1 = p)
    (hp : normSq p = R) (hc : ∀ s, normSq (c s) ≤ R) (he : ∀ t, normSq (e t) ≤ R)
    (e0 : normSq (e 0) = R) (e1 : normSq (e 1) = R)
    (w0 : 0 < wedge p (e 0)) (w1 : wedge p (e 1) < 0) : ∃ s t, c s = e t := by
  by_contra none
  push_neg at none
  let F : C(J × J, ℂ) := ⟨fun z => c z.1 - e z.2, by fun_prop⟩
  obtain ⟨L, hL⟩ := exists_log F fun z => sub_ne_zero.mpr (none _ _)
  have nn : normSq (-p) = R := by rw [normSq_neg, hp]
  have i0 := inner_lt (he 0) hp (fun h => none 1 0 (by rw [c1, h]))
  have i1 := inner_lt (he 1) hp (fun h => none 1 1 (by rw [c1, h]))
  have j0 := inner_lt (he 0) nn (fun h => none 0 0 (by rw [c0, h]))
  have j1 := inner_lt (he 1) nn (fun h => none 0 1 (by rw [c0, h]))
  have hR : 0 < R := by
    rw [← hp]; apply normSq_pos.mpr; rintro rfl; simp [wedge] at w0
  rw [normSq_apply] at hp e0 e1
  simp only [neg_re, neg_im] at j0 j1
  unfold wedge at w0 w1
  -- the four corners
  have a1 : (L (0, 0)).im < (L (1, 0)).im := by
    refine turns_with (g := fun s => F (s, 0)) (l := fun s => L (s, 0)) (u := -e 0)
      (by fun_prop) (by fun_prop) (fun s => hL (s, 0)) (fun s => ?_) (a := 0) (b := 1) ?_
    · have := inner_lt (hc s) (by rw [normSq_apply]; exact e0) (none s 0)
      simp [F]; nlinarith
    · simp only [F, wedge, ContinuousMap.coe_mk, c0, c1, sub_re, sub_im, neg_re, neg_im]; nlinarith
  have a2 : (L (1, 0)).im < (L (1, 1)).im := by
    refine turns_with (g := fun t => F (1, t)) (l := fun t => L (1, t)) (u := p)
      (by fun_prop) (by fun_prop) (fun t => hL (1, t)) (fun t => ?_) (a := 0) (b := 1) ?_
    · have := inner_lt (he t) (by rw [normSq_apply]; exact hp) (fun h => none 1 t (by rw [c1, h]))
      simp [F, c1]; nlinarith
    · simp only [F, wedge, ContinuousMap.coe_mk, c1, sub_re, sub_im]
      refine pos_of_mul_pos_right (a := R) ?_ hR.le
      have x := mul_pos w0 (sub_pos.mpr i1)
      have y := mul_pos (neg_pos.mpr w1) (sub_pos.mpr i0)
      have k : R * ((e 0).re * (e 1).im - (e 0).im * (e 1).re) =
        (p.re * (e 0).re + p.im * (e 0).im) * (p.re * (e 1).im - p.im * (e 1).re) -
        (p.re * (e 0).im - p.im * (e 0).re) * (p.re * (e 1).re + p.im * (e 1).im) := by
        rw [← hp]; ring
      nlinarith
  have a3 : (L (1, 1)).im < (L (0, 1)).im := by
    refine turns_with (g := fun s => F (s, 1)) (l := fun s => L (s, 1)) (u := -e 1)
      (by fun_prop) (by fun_prop) (fun s => hL (s, 1)) (fun s => ?_) (a := 1) (b := 0) ?_
    · have := inner_lt (hc s) (by rw [normSq_apply]; exact e1) (none s 1)
      simp [F]; nlinarith
    · simp only [F, wedge, ContinuousMap.coe_mk, c0, c1, sub_re, sub_im, neg_re, neg_im]; nlinarith
  have a4 : (L (0, 1)).im < (L (0, 0)).im := by
    refine turns_with (g := fun t => F (0, t)) (l := fun t => L (0, t)) (u := -p)
      (by fun_prop) (by fun_prop) (fun t => hL (0, t)) (fun t => ?_) (a := 1) (b := 0) ?_
    · have := inner_lt (he t) nn (fun h => none 0 t (by rw [c0, h]))
      simp only [neg_re, neg_im] at this
      simp [F, c0]; nlinarith
    · simp only [F, wedge, ContinuousMap.coe_mk, c0, sub_re, sub_im, neg_re, neg_im]
      refine pos_of_mul_pos_right (a := R) ?_ hR.le
      have x := mul_pos w0 (sub_pos.mpr j1)
      have y := mul_pos (neg_pos.mpr w1) (sub_pos.mpr j0)
      have k : R * ((e 0).re * (e 1).im - (e 0).im * (e 1).re) =
        (p.re * (e 0).re + p.im * (e 0).im) * (p.re * (e 1).im - p.im * (e 1).re) -
        (p.re * (e 0).im - p.im * (e 0).re) * (p.re * (e 1).re + p.im * (e 1).im) := by
        rw [← hp]; ring
      nlinarith
  linarith

end MRCN.Split.Pseudolinear.Disk

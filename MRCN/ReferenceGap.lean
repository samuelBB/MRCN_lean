import MRCN.FrameFloor
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Template
open Slots Bypass Size Finset
variable {h K : ℕ} (B : Bank (capacity h))

theorem dense_ceiling (x : Graph.Vertex (dense B) → Pt) :
    Precision.crossings (plainGraph B) x ≤ target (dense B) + Weighted.risk h := by
  let W := dense B
  let U := Strip.relabel W (fun i u => x (.inr ⟨i,true,u⟩)) (fun i u => x (.inr ⟨i,false,u⟩))
  let z := fun v => x (.inl v)
  let D := spec B
  have c : Counts W D.owner h := Source.counts (Slots.small (original B)) (reversal B)
  have t : Counts U D.owner h := ⟨c.loads,c.rows,c.upper,c.lo,c.hi,c.widths⟩
  have f := Record.fit_of_size U (fun i => (Size.widths (t.widths i)).1)
  change Graph.properCount W D.p D.m x ≤ _
  rw [Graph.counted,Graph.unpack]
  have a := defect U z D.p D.m f
  have u := le_add_of_nonneg_right (a:=controlled U z D.p D.m) (sum_nonneg (s:=univ) fun i _ => penalty_nn (U i) z D.p D.m)
  have b : budget (readers U) ≤ Weighted.risk h := by
    unfold Weighted.risk
    linarith only [(budget_range t).2,sq_nonneg ((2:ℝ)^h)]
  exact add_le_add (u.trans a) ((residual_cap U z D.p D.m).trans b)

theorem heavy_ceiling (x : Copies.X (splitCount B) (Lab h) → Pt) :
    Weighted.score (heavyGraph B) (weights B) x ≤
      Weighted.reference (light B) (Band.whole (spec B) h) + Weighted.risk h := by
  obtain ⟨y,_,a⟩ := Copies.project (light B) (splitCount B) (Weighted.fee (spec B) h) x
  refine (le_add_of_nonneg_right ?_).trans (a.trans (add_le_add le_rfl
    (Weighted.residual_cap (spec B) (Slots.small (original B)))))
  refine sum_nonneg fun i _ => ?_
  unfold Weighted.charge
  split <;> positivity

def Enough (h K : ℕ) (δ : ℝ) :=
  10^12 ≤ δ*((2:ℝ)^h)^2*(h+1:ℝ)*(K+1:ℝ)

theorem pay_gap {δ a t x y : ℝ} (band : K ≤ h) (nn : 0 ≤ δ) (lt : δ ≤ 1)
    (en : Enough h K δ) (l : (block h)^2/2 ≤ t)
    (c : x ≤ t + Weighted.risk h) (p : t ≤ y + 10^14*(2:ℝ)^h*a)
    (bill : (K+1:ℝ)*a ≤ 2*2^h*h) :
    (1-δ)*x ≤ y := by
  have e : (K+1:ℝ) ≤ h+1 := by exact_mod_cast Nat.succ_le_succ band
  have u := mul_le_mul_of_nonneg_right e (sq_nonneg ((2:ℝ)^h))
  have v := mul_le_mul_of_nonneg_left bill (show 0 ≤ (2:ℝ)^h by positivity)
  unfold Enough at en
  have j := mul_le_mul_of_nonneg_right en (show 0 ≤ ((2:ℝ)^h)^2*(h+1:ℝ) by positivity)
  have pay : Weighted.risk h + 10^14*(2:ℝ)^h*a ≤ δ*(block h^2/2) := by
    apply le_of_mul_le_mul_left _ (show 0 < (K+1:ℝ) by positivity)
    unfold Weighted.risk block
    linarith only [u,v,j,sq_nonneg ((2:ℝ)^h),
      show 0 ≤ ((2:ℝ)^h)^2*h by positivity]
  have r : 0 ≤ Weighted.risk h := by unfold Weighted.risk;positivity
  linarith only [p,pay,mul_le_mul_of_nonneg_left c (sub_nonneg.mpr lt),
    mul_le_mul_of_nonneg_left l nn,mul_nonneg nn r]
end MRCN.Template

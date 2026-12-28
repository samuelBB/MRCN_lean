import MRCN.BandSites
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace MRCN.Template
open Slots Bypass Size Finset
open scoped Classical
variable {h : ℕ} (B : Bank (capacity h))

def block (h : ℕ) := 32*((2:ℝ)^h)^2*(h+1:ℝ)
def frame (j : Fin 5) : Line h := .inr (.inl j)

theorem frame_size (j : Fin 5) :
    block h ≤ q (dense B (frame j)).k ^ 2 ∧ block h ≤ (Band.whole (spec B) h (frame j):ℝ) := by
  have c : Counts (dense B) (spec B).owner h := Source.counts (Slots.small (original B)) (reversal B)
  have e : (spec B).owner (frame j) = none := rfl
  have pos : (0:ℝ) < 2^h := by positivity
  constructor
  · have a := (Real.sqrt_le_iff.mp (Size.widths (c.widths (frame j))).2.1).2
    rw [e,request,cost,mul_comm ((2:ℝ)^h) (h+1:ℝ),← mul_assoc,mul_div_cancel_right₀ _ pos.ne'] at a
    have t := mul_le_mul_of_nonneg_right (budget_range c).1 (show (0:ℝ) ≤ h+1 by positivity)
    unfold q block
    linarith only [a,t,Nat.cast_nonneg (α:=ℝ) (dense B (frame j)).k]
  · rw [Band.whole_cost,e,cost,Weighted.unitFee,block]
    push_cast
    linarith only [show 0 ≤ ((2:ℝ)^h)^2*(h+1:ℝ) by positivity]

theorem from_pair {I : Type} [Fintype I] [DecidableEq I] (f : I → I → ℝ)
    (nn : ∀ i j, 0 ≤ f i j) (i j : I) (ne : i ≠ j) :
    f i j ≤ ∑ a, ∑ b, if a = b then 0 else f a b := by
  have n (a b : I) : 0 ≤ if a = b then 0 else f a b := by split <;> [exact le_rfl;exact nn _ _]
  have t := summand _ (n i) (mem_univ j)
  rw [if_neg ne] at t
  exact t.trans (summand _ (fun a => sum_nonneg fun b _ => n a b) (mem_univ i))

theorem floor_dense : (block h)^2/2 ≤ target (dense B) := by
  let W := dense B
  have nn (i j) : 0 ≤ betweenMax (W i) (W j) := by unfold betweenMax;positivity
  have a := from_pair _ nn (frame 0) (frame 1) (by simp [frame])
  have b := mul_le_mul (frame_size B 0).1 (frame_size B 1).1
    (show 0 ≤ block h by unfold block;positivity) (sq_nonneg _)
  have t : block h ^ 2 ≤ betweenMax (W (frame 0)) (W (frame 1)) := by
    rw [sq,betweenMax]
    exact le_trans b ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  unfold target
  refine le_add_of_nonneg_of_le (sum_nonneg ?_) (div_le_div_of_nonneg_right (t.trans a) (by norm_num))
  intro i _
  have u : 0 ≤ q (dense B i).k-1 := by unfold q;linarith [Nat.cast_nonneg (α:=ℝ) (dense B i).k]
  have v := qpos (dense B i).k
  unfold withinMax ownMax
  positivity

theorem floor_heavy : (block h)^2/2 ≤ Weighted.reference (light B) (Band.whole (spec B) h) := by
  let w := Band.whole (spec B) h
  have nn (i j) : 0 ≤ (w i:ℝ)*w j := by positivity
  have a := from_pair _ nn (frame 0) (frame 1) (by simp [frame])
  have b := mul_le_mul (frame_size B 0).2 (frame_size B 1).2
    (show 0 ≤ block h by unfold block;positivity) (Nat.cast_nonneg _)
  rw [sq]
  refine le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (b.trans a) (by norm_num)) ?_
  refine sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => ?_)
  unfold Weighted.allowance Weighted.inner Weighted.outer
  split <;> positivity
end MRCN.Template

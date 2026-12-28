import MRCN.PartialWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace MRCN.Template
open Slots Bypass Finset Size Real
variable {h : ℕ} (B : Bank (capacity h))

theorem sparse (j : Id h) : ((light B (cmp j)).R.card:ℝ) ≤ 45 ∧
    ((dense B (cmp j)).R.card:ℝ) ≤ 47 := by
  have a : ((spec B).used (cmp j)).card ≤ 45 := used_le (original B) j
  have b : (dense B (cmp j)).R.card = ((spec B).used (cmp j)).card + 2 :=
    Source.card (spec B) h (reversal B) (cmp j)
  constructor
  · exact_mod_cast a
  · rw [b]
    exact_mod_cast (show ((spec B).used (cmp j)).card + 2 ≤ 47 by omega)

theorem dense_cost (j : Id h) :
    ownMax (dense B (cmp j)) ≤ 10^14 * (2:ℝ)^h * price h j.val := by
  let T := dense B (cmp j)
  have c : Counts (dense B) (spec B).owner h :=
    Source.counts (Slots.small (original B)) (reversal B)
  have u := width_upper c (cmp j)
  let x : ℝ := (2:ℝ)^h * price h j.val
  have a : 1 ≤ x := one_le_mul_of_one_le_of_one_le (leaf h) (by
    exact_mod_cast (show 1 ≤ price h j.val from positive))
  have b : (1:ℝ) ≤ √x := by simpa using sqrt_le_sqrt a
  have d : (T.R.card:ℝ) ≤ 47 := (sparse B j).2
  have sz : q T.k ≤ 101000 * √x := by
    change q T.k ≤ 8*(T.R.card:ℝ)+3+100000*√((2:ℝ)^h)*√(price h j.val:ℝ) at u
    rw [mul_assoc (100000:ℝ),← sqrt_mul (by positivity : (0:ℝ) ≤ 2^h)] at u
    change q T.k ≤ 8*(T.R.card:ℝ)+3+100000*√x at u
    linarith
  have sq := pow_le_pow_left₀ (qpos _).le sz 2
  rw [mul_pow,sq_sqrt (zero_le_one.trans a)] at sq
  change q T.k ^ 2 + 2*T.R.card*q T.k*(q T.k-1) ≤ _
  have v := mul_le_mul_of_nonneg_right d (sq_nonneg (q T.k))
  have w := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.R.card) (qpos T.k).le
  unfold x at sq a
  linarith only [v,w,sq,a]

theorem heavy_cost (j : Id h) :
    (Band.whole (spec B) h (cmp j):ℝ) * (light B (cmp j)).R.card ≤
      10^14 * (2:ℝ)^h * price h j.val := by
  rw [Band.whole_cost]
  change ((Weighted.unitFee h:ℕ):ℝ) * (price h j.val:ℝ) * _ ≤ _
  unfold Weighted.unitFee
  push_cast
  have e := mul_le_mul_of_nonneg_left (sparse B j).1
    (show 0 ≤ (2:ℝ)^h * price h j.val by positivity)
  linarith only [e,show 0 ≤ (2:ℝ)^h * price h j.val by positivity]

theorem cost_sum (g : ℕ → Bool) (f : Line h → ℝ)
    (c : ∀ j, f (cmp j) ≤ 10^14*(2:ℝ)^h*price h j.val) :
    (∑ i, if omitRow g i then f i else 0) ≤ 10^14*(2:ℝ)^h*loss h g := by
  have e : (loss h g:ℝ) = ∑ j : Id h, if g j.val then (price h j.val:ℝ) else 0 := by
    unfold loss
    rw [← sum_charge,Fin.sum_univ_eq_sum_range (fun j => if g j then (price h j:ℝ) else 0)]
    push_cast
    rfl
  rw [e,mul_sum]
  simp only [Line,Fintype.sum_sum_type,Fintype.sum_prod_type,Reg,omitRow,
    Bool.false_eq_true,if_false,sum_const_zero,zero_add,Fintype.sum_unique]
  refine sum_le_sum fun j _ => ?_
  split
  · exact c j
  · simp
end MRCN.Template

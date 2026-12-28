import MRCN.BandBits
set_option autoImplicit false
noncomputable section
namespace MRCN.Band
open Size Record Bypass Finset
open scoped Classical
variable {h n : ℕ} {B U C δ : ℝ}

/-- The accuracy condition uses k = n+1, H = h+1 and r = 2^h. -/
def Tolerance (h n : ℕ) (δ : ℝ) :=
  10^30*δ*((2:ℝ)^h)^2*(h+1:ℝ)*(n+1:ℝ) ≤ 1

theorem slack (size : n ≤ h) (nn : 0 ≤ δ) (tol : Tolerance h n δ)
    (base : ((2:ℝ)^h)^2 ≤ B)
    (upper : U ≤ 10^30*((2:ℝ)^h)^4*(h+1:ℝ)^2)
    (budget : C ≤ B + δ*U) : (n+1:ℝ)*C ≤ 2*B*(h+1:ℝ) := by
  have a := mul_le_mul_of_nonneg_left upper (show 0 ≤ (n+1:ℝ)*δ by positivity)
  have b := mul_le_mul_of_nonneg_right tol (show 0 ≤ ((2:ℝ)^h)^2*(h+1:ℝ) by positivity)
  have c := mul_le_mul_of_nonneg_right base (show 0 ≤ (h+1:ℝ) by positivity)
  have d := mul_le_mul_of_nonneg_left (show (n+1:ℝ) ≤ h+1 by exact_mod_cast Nat.succ_le_succ size)
    ((sq_nonneg _).trans base)
  unfold Tolerance at tol
  linarith only [a,b,c,d,mul_le_mul_of_nonneg_left budget (show 0 ≤ (n+1:ℝ) by positivity)]

theorem protect (pos : 0 < B) (cap : (n+1:ℝ)*C ≤ 2*B*(h+1:ℝ)) (c : 0 ≤ C) :
    C < 32*B*(h+1:ℝ) := by
  linarith only [cap,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) c,
    show 0 < B*(h+1:ℝ) by positivity]

variable {I V : Type} [Fintype I] {W : I → Row V} {owner : I → Option ℕ}

theorem dense_upper (e : Counts W owner h) :
    target W ≤ 10^30*((2:ℝ)^h)^4*(h+1:ℝ)^2 := by
  have a := target_bound W (fun i => (widths (e.widths i)).1)
  have g : 0 ≤ energy W := sum_nonneg fun i _ => sq_nonneg _
  have b := pow_le_pow_left₀ g (energy_upper e) 2
  linarith only [a,b,show 0 ≤ ((2:ℝ)^h)^4*(h+1:ℝ)^2 by positivity]

theorem dense_loss (c : Counts W owner h) (z : V → Pt) (p m : V)
    (size : n ≤ h) (nn : 0 ≤ δ) (tol : Tolerance h n δ)
    (good : (1-δ)*target W ≤ score W z p m) :
    (∀ i, owner i = none → Good (W i) z p m) ∧
    16*(n+1)*loss h (deleted W z p m owner) ≤ 2^h*(h+1) := by
  let B := budget (readers W)
  have pos : 0 < B := (show (0:ℝ) < (2^h)^2 by positivity).trans_le (budget_range c).1
  have fits := fit_of_size W (fun i => (widths (c.widths i)).1)
  have b := defect_budget W z p m (L:=δ*target W) fits (by linarith only [good])
  have t := slack size nn tol (budget_range c).1 (dense_upper c) b
  have nn' := fun i => penalty_nn (W i) z p m
  constructor
  · intro i e
    by_contra bad
    have u := summand _ nn' (mem_univ i)
    rw [penalty,if_neg bad] at u
    have q := protect pos t (sum_nonneg fun i _ => nn' i)
    have pr : 32*B*cost h (owner i) ≤ ((W i).k:ℝ)^2*2^h :=
      (div_le_iff₀ (by positivity : (0:ℝ)<2^h)).mp
        (Real.sqrt_le_iff.mp (widths (c.widths i)).2.1).2
    rw [e,cost] at pr
    linarith only [pr,mul_lt_mul_of_pos_right (u.trans_lt q) (show (0:ℝ)<2^h by positivity)]
  · refine cost_of_erasure owner _ nn' pos ?_ t
    intro v e
    obtain ⟨i,hi,bad⟩ := of_decide_eq_true e
    refine ⟨i,hi,?_⟩
    rw [penalty,if_neg bad]
    exact (charged_price c).2 i v hi
end MRCN.Band

import MRCN.Select
set_option autoImplicit false
noncomputable section
namespace MRCN.Band
open Weighted Copies Finset Record
open scoped Classical
variable {I V : Type} [Fintype I] (D : Source.Raw I V) (h : ℕ)

def extra (i : I) : ℕ := if D.owner i = none then h else 0
def whole := effective (extra D h) (fee D h)

omit [Fintype I] in
theorem whole_cost (i) : (whole D h i:ℝ) = (unitFee h:ℝ)*Size.cost h (D.owner i) := by
  cases e : D.owner i <;> simp [whole,extra,effective,fee,e,Weighted.load,Size.cost]
  ring

theorem sum_extra (e : Size.Loads D.owner h) :
    (∑ i, extra D h i) ≤ 37*2^h := by
  have u := Nat.mul_le_mul e.shared (show h ≤ 2^h from Nat.lt_two_pow_self.le)
  unfold extra
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact u

variable [Fintype V] {D h}
theorem protected_mass (sz : Source.LinearSize D h) :
    mass (weights (table D) (whole D h)) ≤ 10^15*((2:ℝ)^h)^2*(h+1:ℝ) := by
  have hi : mass (whole D h) ≤ 10^14*((2:ℝ)^h)^2*(h+1:ℝ) := by
    simp only [mass,whole_cost,← mul_sum]
    apply (mul_le_mul_of_nonneg_left (Size.mass_cost _ _ sz.loads)
      (Nat.cast_nonneg (α:=ℝ) (unitFee h))).trans
    simp only [unitFee,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [show 0 ≤ ((2:ℝ)^h)^2*(h+1:ℝ) by positivity]
  have low : (2:ℝ)^h ≤ ((2:ℝ)^h)^2*(h+1:ℝ) := by
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (by simp))
    simpa [sq] using (le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^h by positivity) (Size.leaf h))
  rw [weight_mass]
  linarith only [low,Size.leaf h,hi,light_cap D sz]

theorem weighted_upper (sz : Source.LinearSize D h) (src : Source.realizable D) :
    reference (table D) (whole D h) ≤ 10^30*((2:ℝ)^h)^4*(h+1:ℝ)^2 := by
  obtain ⟨y,_,u⟩ := completeness (table D) (whole D h) src
  rw [asSum] at u
  apply (u.trans (bounds _ _).2).trans
  apply le_trans (pow_le_pow_left₀ (show 0 ≤ mass (weights (table D) (whole D h))
    from sum_nonneg fun i _ => Nat.cast_nonneg _) (protected_mass sz) 2)
  exact le_of_eq (by ring)

omit [Fintype I] [Fintype V] in
theorem full_price (i : I) :
    (2:ℝ)^h*(whole D h i:ℝ) = 32*risk h*Size.cost h (D.owner i) := by
  rw [whole_cost]
  simp only [unitFee,risk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring
end MRCN.Band

import MRCN.Penalty
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace MRCN.Sample
open Finset
variable {U E : Type} [DecidableEq U] [Fintype U]

def Sensor.target (p : Sensor U) (z : U → ℝ) := max 1 (p.eval z)

theorem contact (p : Sensor U) (z : U → ℝ) :
    p.target z - p.eval z = p.slack z := by
  unfold Sensor.target Sensor.slack
  rcases le_total 1 (p.eval z) with e|e
  · rw [max_eq_right e,max_eq_left (sub_nonpos.mpr e),sub_self]
  · rw [max_eq_left e,max_eq_right (sub_nonneg.mpr e)]

theorem touch (p : Sensor U) (z y : U → ℝ) :
    p.slack y ^ 2 ≤ (p.target z - p.eval y)^2 := by
  unfold Sensor.slack Sensor.target
  rcases le_total 0 (1-p.eval y) with e|e
  · rw [max_eq_right e]
    exact pow_le_pow_left₀ e (sub_le_sub (le_max_left _ _) le_rfl) _
  · rw [max_eq_left e];simpa using sq_nonneg (max 1 (p.eval z) - p.eval y)

theorem adjust (p : Sensor U) (z : U → ℝ) (i : U) :
    HasDerivAt (fun d => (p.target z-p.eval (move z i d))^2)
      (-2*(p.slack z*p.slope z i)) 0 := by
  have e := ((p.reading z i).const_sub (p.target z)).fun_pow 2
  simpa [contact,mul_assoc] using e

variable [Fintype E] (P : E → Sensor U) (z : U → ℝ) (i : U)

omit [Fintype E] in
theorem energy_deriv :
    HasDerivAt (fun d => energy (move z i d)) (6*z i^5) 0 := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun j _ => (speed z i j).fun_pow 6)
  simpa [energy,hit,mul_ite] using h

theorem penalty_eq {t : ℝ} (ht : 0 < t) (m : ∀ y, penalty P t z ≤ penalty P t y) :
    z i ^ 5 = t * pressure P z i := by
  let F := fun d => energy (move z i d) + (3*t) *
    ∑ e, ((P e).target z-(P e).eval (move z i d))^2
  have h : IsLocalMin F 0 := by
    apply Filter.Eventually.of_forall
    intro d
    have a : F 0 = penalty P t z := by simp only [F,still,contact,penalty,fee]
    exact a.le.trans ((m _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum fun e _ => touch (P e) z (move z i d)) (by positivity))))
  have s := HasDerivAt.fun_sum (u:=univ) (fun e _ => adjust (P e) z i)
  have g := h.hasDerivAt_eq_zero ((energy_deriv z i).fun_add (s.const_mul (3*t)))
  rw [← mul_sum] at g
  unfold pressure
  linarith only [g]

theorem stationary {t : ℝ} (ht : 0 < t) (m : ∀ y, penalty P t z ≤ penalty P t y) :
    Stationary z ((Fintype.card E:ℝ)*128+1) t := by
  intro j
  refine ⟨pressure P z j,penalty_eq P z j ht m,?_⟩
  intro u d
  obtain ⟨f,a,b,c⟩ := pressure_bound P j u d
  exact ⟨f,fun k => (a k).trans (le_add_of_nonneg_right zero_le_one),b,c⟩
end MRCN.Sample

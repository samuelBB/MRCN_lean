import MRCN.Sensors
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace MRCN.Sample
open Finset
variable {U E : Type} [DecidableEq U] [Fintype U] [Fintype E] (P : E → Sensor U) (t : ℝ)

def energy (z : U → ℝ) := ∑ i, z i ^ 6
def fee (z : U → ℝ) := ∑ e, (P e).slack z ^ 2
def penalty (z : U → ℝ) := energy z + 3*t*fee P z

theorem fee_nn (z : U → ℝ) : 0 ≤ fee P z := sum_nonneg fun _ _ => sq_nonneg _
omit [DecidableEq U] in
theorem energy_nn (z : U → ℝ) : 0 ≤ energy z := sum_nonneg fun _ _ => by positivity

theorem cont : Continuous (penalty P t) := by
  apply Continuous.add
  · exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow _
  · apply continuous_const.mul
    refine continuous_finset_sum _ fun e _ => Continuous.pow ?_ _
    apply continuous_const.max
    apply continuous_const.sub
    exact (P e).cont

theorem inside {A : ℝ} {z : U → ℝ} (a : 0 < t) (b : penalty P t z ≤ A) (i : U) :
    |z i| ≤ A+1 := by
  have u : z i ^ 6 ≤ energy z := single_le_sum (f:=fun j => z j ^ 6)
    (fun _ _ => by positivity) (mem_univ i)
  have d := (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 3*t)
    (fee_nn P z)) : energy z ≤ penalty P t z)
  have g := u.trans (d.trans b)
  have h := (energy_nn z).trans (d.trans b)
  by_cases e : |z i| ≤ 1
  · linarith
  have v := pow_le_pow_right₀ (le_of_not_ge e) (show 1 ≤ 6 by decide)
  rw [pow_one,Even.pow_abs (by decide : Even 6)] at v
  linarith

theorem minimum (ht : 0 < t) (w : U → ℝ) (ok : ∀ e, 1 ≤ (P e).eval w) :
    ∃ z, (∀ y, penalty P t z ≤ penalty P t y) ∧ penalty P t z ≤ energy w := by
  have zero : fee P w = 0 := sum_eq_zero fun e _ => by
    rw [Sensor.slack,max_eq_left (sub_nonpos.mpr (ok e))];norm_num
  have val : penalty P t w = energy w := by simp [penalty,zero]
  let A := energy w + 1
  let S := Set.Icc (fun _ : U => -A) (fun _ => A)
  have incl (y) (e : penalty P t y ≤ energy w) : y ∈ S :=
    ⟨fun i => (abs_le.mp (inside P t ht e i)).1,fun i => (abs_le.mp (inside P t ht e i)).2⟩
  have s := incl w val.le
  obtain ⟨z,_,m⟩ := isCompact_Icc.exists_isMinOn ⟨w,s⟩ (cont P t).continuousOn
  have r : penalty P t z ≤ energy w := (m s).trans val.le
  refine ⟨z,fun y => ?_,r⟩
  rcases le_total (penalty P t y) (energy w) with h|h
  · exact m (incl y h)
  · exact r.trans h

theorem margin {w z : U → ℝ} (ht : 0 < t) (big : 4*energy w < t)
    (sm : penalty P t z ≤ energy w) (e : E) : 1/2 ≤ (P e).eval z := by
  by_contra! n
  have b : 1/2 ≤ (P e).slack z := le_max_of_le_right (by linarith)
  have u : (P e).slack z ^ 2 ≤ fee P z :=
    single_le_sum (f:=fun i => (P i).slack z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e)
  have v := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) b 2).trans u
  unfold penalty at sm
  linarith only [ht,big,sm,energy_nn z,mul_le_mul_of_nonneg_left v ht.le]
end MRCN.Sample

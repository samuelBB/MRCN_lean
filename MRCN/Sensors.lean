import MRCN.Pressure
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.ProperSpace.Real
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section
namespace MRCN.Sample
open Finset
variable {U E : Type} [DecidableEq U]
def move (z : U → ℝ) (i : U) (d : ℝ) := fun j => z j + d*hit i j
@[simp] theorem still (z : U → ℝ) (i : U) : move z i 0 = z := by funext; simp [move]
theorem speed (z : U → ℝ) (i j : U) :
    HasDerivAt (fun d => move z i d j) (hit i j) 0 := by
  simpa [move] using (((hasDerivAt_id' (0:ℝ)).mul_const (hit i j)).const_add (z j))

variable [Fintype U]

theorem Rep.increase {a C D : ℝ} {z : U → ℝ} {k : ℕ}
    (e : Rep z k C a) (p : C ≤ D) : Rep z k D a := by
  intro u h
  obtain ⟨f,r,s,t⟩ := e u h
  exact ⟨f,fun j => (r j).trans p,s,t⟩

/-- A continuous test with a designated derivative and a cubic
coefficient estimate for the force at every point. -/
structure Sensor (U : Type) [DecidableEq U] [Fintype U] where
  eval : (U → ℝ) → ℝ
  slope : (U → ℝ) → U → ℝ
  cont : Continuous eval
  reading : ∀ z i, HasDerivAt (fun d => eval (move z i d)) (slope z i) 0
  poly : ∀ z i, Rep z 3 128 ((max 0 (1-eval z))*slope z i)

def Sensor.slack (p : Sensor U) (z : U → ℝ) := max 0 (1-p.eval z)

def line (p : Test U) : Sensor U where
  eval := p.eval
  slope := p.slope
  cont := by
    have ev (i : U) : Continuous (fun z : U → ℝ => z i) := continuous_apply _
    exact continuous_const.mul (((ev p.y).sub ((ev p.a).mul (ev p.x))).sub (ev p.c))
  reading := by
    intro z i
    have e := ((((speed z i p.y).fun_sub ((speed z i p.a).fun_mul (speed z i p.x))).fun_sub
      (speed z i p.c)).const_mul p.s)
    simpa only [still,Test.slope,Test.eval] using e
  poly := fun z i => (pressure_poly (z:=z) p i).increase (by norm_num)

variable [Fintype E]
def pressure (P : E → Sensor U) (z : U → ℝ) (i : U) := ∑ e, (P e).slack z * (P e).slope z i

theorem pressure_bound (P : E → Sensor U) {z : U → ℝ} (i : U) :
    Rep z 3 (Fintype.card E*128) (pressure P z i) :=
  Rep.sum (fun e => (P e).poly z i)
end MRCN.Sample

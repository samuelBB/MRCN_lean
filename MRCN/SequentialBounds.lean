import MRCN.SequentialWiring
import MRCN.ChargeBound

/-! Cubic envelopes for the sequential C.3 map, including rejection.
The counter combines the field clock and declared downstream charges. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Charge Charge.Bound

private def testsPoly : Bound := input*(input+1)
private def widthPoly : Bound := (3*input+2+13)*6+3

def sweepSizePoly : Bound := (504*testsPoly*3+2)*(2*widthPoly+2)+1+7

private def sweepWorkPoly : Bound :=
  let m := input
  let t := testsPoly
  -- Use the independent square estimate to avoid squaring the quadratic envelope.
  let q := (2*m)*((m+1)*(m+1))
  2*m*m + (m+4*(m+m*m)+1) + (48*q+12*t+30*(m+855*t+1))

def sweepCostPoly : Bound :=
  let t := testsPoly
  let w := widthPoly
  let arith := fixed (weightF.nodes+cutoffF.nodes) * (17*w*w+10*w+3)
  let price := (w+18*t*(w+2)) + (w+216*t*(w+2)) + arith + 18*t+216*t+4*w+1
  let writer := (504*t*3+2)*(12*w+8)+1
  6*input+2 + (sweepWorkPoly + (price + writer) + 7)

theorem sweepSizePoly_eq (m : ℕ) : sweepSizePoly.eval m = sweepLength m + 7 := rfl

theorem sweepCostPoly_eq (m : ℕ) :
    sweepCostPoly.eval m = 6*m+2 + (sweepLimit m + 7) := rfl

theorem sequential_correct (x : List Bool) :
    stretchLanguage x ↔ weightedLanguage (sequential x).1 := by
  rw [(sequential_spec x).1]
  exact (binary_reduction x).1

def sequentialMap : Reduction stretchLanguage weightedLanguage sequential where
  size := sweepSizePoly
  cost := sweepCostPoly
  correct := sequential_correct
  length_le x := (sequential_spec x).2.1
  cost_le x := (sequential_spec x).2.2

theorem sequential_degrees (x : List Bool) :
    (sequential x).1.length ≤ sweepSizePoly.coeff * (x.length+1)^3 ∧
    (sequential x).2 ≤ sweepCostPoly.coeff * (x.length+1)^3 :=
  ⟨(sequentialMap.length_le x).trans (sweepSizePoly.le _),
   (sequentialMap.cost_le x).trans (sweepCostPoly.le _)⟩

end MRCN.Incidence.Wiring

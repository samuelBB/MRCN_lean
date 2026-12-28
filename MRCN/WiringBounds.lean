import MRCN.ChargeBound
import MRCN.WiringBinary

/-! Check the degrees of the two C.3 bounds in the compositional model. -/
set_option autoImplicit false
namespace MRCN.Incidence.Wiring
open Charge Charge.Bound

private def cells : Bound := (input+1).power 2
private def signs : Bound := cells*input
private def testsBound : Bound := input+signs
private def width : Bound := (3*input+2+13)*6+3

def sizePoly : Bound := (504*testsBound*3+2)*(2*width+2)+1+7

private def listPoly : Bound :=
  let m := input
  let t := testsBound
  2*m*cells + (m+4*(cells+signs)+1) +
    (4*t*(4*t*(4*t+4)+3)+30*(cells+855*t+1))

private def pricePoly : Bound :=
  let t := testsBound
  let w := width
  let arith := fixed (weightF.nodes+cutoffF.nodes) * (17*w*w+10*w+3)
  (w+18*t*(w+2)) + (w+216*t*(w+2)) + arith + 18*t+216*t+4*w+1

def chargePoly : Bound :=
  let writer := (504*testsBound*3+2)*(12*width+8)+1
  6*input+1 + (listPoly + (pricePoly + writer) + 7)

theorem sizePoly_eq (m : ℕ) : sizePoly.eval m = outputBound m m + 7 := rfl

theorem chargePoly_eq (m : ℕ) : chargePoly.eval m = binaryBound m := rfl

def chargedMap : Reduction stretchLanguage weightedLanguage binary where
  size := sizePoly
  cost := chargePoly
  correct x := (binary_reduction x).1
  length_le x := (binary_reduction x).2.1
  cost_le x := (binary_reduction x).2.2

theorem binary_degrees (x : List Bool) :
    (binary x).1.length ≤ sizePoly.coeff * (x.length+1)^4 ∧
    (binary x).2 ≤ chargePoly.coeff * (x.length+1)^9 :=
  ⟨(chargedMap.length_le x).trans (sizePoly.le _),
   (chargedMap.cost_le x).trans (chargePoly.le _)⟩

theorem binary_pullback (h : ETR.NPMember weightedLanguage List.length) :
    ETR.NPMember stretchLanguage List.length :=
  chargedMap.pullback h

end MRCN.Incidence.Wiring

import MRCN.BoundedMembership
import MRCN.StackTape

/-! C.3 on every input, with a single tape machine and the actual
output record. Source hardness is external. -/
set_option autoImplicit false
namespace MRCN.Machines.Wire
open Incidence.Wiring Incidence.Compute Tapes

def transducer := simulate reduction

/-- Tape 2 starts with the raw input and ends with the serialized bounded
graph. The result also gives the integer threshold interpretation and
the selector formula on precisely that graph. -/
theorem tape_reduction (x : List Bool) :
    ∃ (s : Work Reg → Tape Cell) (o : Output),
      transducer.step^[2 * (clockPoly.coeff * (x.length+1)^5)]
        (transducer.start,load ∘ input x) = (.inr (),s) ∧
      s (.inr 2) = load (word (outputBits o)) ∧
      outputBits o = (binary x).1 ∧
      (outputBits o).length ≤ sweepSizePoly.coeff * (x.length+1)^3 ∧
      o.Bounded ∧ (stretchLanguage x ↔ o.Attains) ∧
      (stretchLanguage x ↔ ETR.Holds o.certificate) ∧
      ∀ h : o.Valid, stretchLanguage x ↔
        ∃ d, (o.threshold : ℝ) ≤ Weighted.score (o.ends h) o.weight d := by
  obtain ⟨s,run,out⟩ := polynomial_runs x
  obtain ⟨b,yes,_⟩ := total_spec x
  let o := (onInput x).1
  have bits : outputBits o = (binary x).1 := (binary_spec x).1.symm
  refine ⟨load ∘ s,o,halts _ run,?_,bits,?_,b,yes,?_,fun h => yes.trans (o.integer_iff h)⟩
  · rw [bits,Function.comp_apply,out]
  · rw [bits,← (sequential_spec x).1]
    exact (sequential_degrees x).1
  · obtain ⟨h,_⟩ := b
    exact yes.trans (o.certificate_iff h).symm

end MRCN.Machines.Wire

import MRCN.ETRHardness
import MRCN.IncidenceHardness
import MRCN.WiringRecover

/-!
# The §5 hardness reduction without the recovery hypothesis

`Raw.recovers` proves the recovery step for every raw diagram, so the reduction from
stretchability of a raw diagram to MRCN holds without hypotheses.
-/

namespace MRCN.ETR
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw Arrangement.Serial Split.Encoded

/-- A raw diagram is stretchable exactly when its reduced instance reaches the threshold. -/
theorem red_correct' [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    Stretchable D ↔ MRCN (red D top) :=
  red_correct D top (recovers D top)

/-- The unit-weight form of `red_correct'`. -/
theorem wred_correct' [NeZero n] (D : Diagram n) (top : Fin n → Bool) :
    Stretchable D ↔
      WMRCN ((input D), List.replicate (input D).edges.length 1, redK D top) :=
  wred_correct D top (recovers D top)

/-- MRCN is in the ETR model and the reduction is correct for every raw diagram, with
polynomial size and declared unit-step cost. -/
theorem mrcn_complete' :
    ETRMember MRCN isize ∧
      ∀ (n : ℕ) [NeZero n] (D : Diagram n) (top : Fin n → Bool),
        (Stretchable D ↔ MRCN (red D top)) ∧ isize (red D top) ≤ hardSize n ∧
          inputSteps D ≤ 2 * n * count n + vcount n + (n * (2 * (n * (count n + 2)) + 3) ^ 2 + 1) +
            n * (count n + 2) * (count n + n + 5) :=
  ⟨mrcn_complete.1, fun n _ D top => mrcn_complete.2 n D top (recovers D top)⟩

end MRCN.ETR

namespace MRCN.Incidence.Wiring
open Arrangement Arrangement.Sweep Arrangement.Sweep.Raw

variable {n : ℕ}

/-- Every raw diagram realized by its incidence source is stretchable. -/
theorem stretchable_of_source' (D : Diagram n) (h : (source D).Realizable) :
    ETR.Stretchable D :=
  stretchable_of_source D (recovers D (marked n)) h

/-- The incidence reduction is correct for every raw diagram. -/
theorem correct' (D : Diagram n) : ETR.Stretchable D ↔ (reduce D).1.Attains :=
  correct D (recovers D (marked n))

/-- The incidence reduction with its size and work bounds, for every raw diagram. -/
theorem reduction' (D : Diagram n) :
    let m := (diagramBits D).length
    (reduce D).1.Bounded ∧ (ETR.Stretchable D ↔ (reduce D).1.Attains) ∧
    (sourceBits (source D)).length ≤ inputBound m m ∧
    (outputBits (reduce D).1).length ≤ outputBound m m ∧
    (reduce D).2 ≤ workBound m :=
  reduction D (recovers D (marked n))

end MRCN.Incidence.Wiring

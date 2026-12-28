import MRCN.NodeTimes
import MRCN.WireSigns

/-! # The 1,164-vertex witness in the uniform XCross model -/
set_option autoImplicit false
set_option Elab.async false
namespace MRCN.Example.Witness
open Split Split.Pseudolinear

/-- Compress the possibly sparse column keys to consecutive abscissa indices.
All comparisons used by the time and sign proofs are preserved. -/
theorem time_certificate : ∃ T : Wire.Times Node 1164, T.Correct orders.turns := by
  letI : LinearOrder Node := LinearOrder.lift' NodeTimes.column NodeTimes.column_injective
  let o := (Fintype.orderIsoFinOfCardEq Node graph_bound.2.1).symm
  have inc {a b : Node} (h : o a < o b) : NodeTimes.column a < NodeTimes.column b :=
    o.lt_iff_lt.mp h
  refine ⟨⟨o.toEquiv,NodeTimes.event,NodeTimes.symmetric,?_,?_⟩,?_⟩
  · exact fun _ _ _ _ ab cd => NodeTimes.unique_event (inc ab) (inc cd)
  · exact fun _ _ _ ab bc => (NodeTimes.triples (inc ab) (inc bc)).1
  · exact fun _ _ _ ab bc => (NodeTimes.triples (inc ab) (inc bc)).2

/-- A single uniform XCross drawing beats every straight placement of
the fixed graph by at least 104 crossing pairs, with unit edge weights. -/
theorem drawing_gap_uniform :
    ∃ arc, crossDrawn (Graph.ends fixed 0 1) arc ∧ ∀ d : Node → Pt,
      Graph.properCount fixed 0 1 d + 104 ≤ arcTotal (Graph.ends fixed 0 1) arc (fun _ => 1) := by
  obtain ⟨T,h⟩ := time_certificate
  exact drawing_gap_times T h

end MRCN.Example.Witness

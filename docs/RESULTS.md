# Results of the paper in Lean

The 42 numbered statements of the paper, with the theorems that state them in Lean. All names are in the namespace `MRCN`, and `Disk` stands for `Split.Pseudolinear.Disk`. [Results.lean](../Results.lean) prints every one of them, and [verification/results.txt](../verification/results.txt) has the output.

A blank remark means that the Lean statement is the one in the paper, up to explicit constants in place of asymptotic notation. **Cited** marks an input from the literature that Lean does not prove, see [CITED_INPUTS.md](CITED_INPUTS.md). Everything else is proved.

The numbers here and in the comments of the Lean files are those of the paper. Results.lean groups the statements by topic, so its order differs in a few places.

## 1. Introduction

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Theorem 1.1 | ∃ℝ-completeness | `Num.straight_tape` ([FormulaTape](../MRCN/FormulaTape.lean)) | Two maps on bit strings: from stretchability of wiring diagrams to the crossing threshold, and from the threshold to true existential sentences over the reals. Both run in polynomial time on a multitape Turing machine. **Cited:** simple stretchability is ∃ℝ-hard. |
| Theorem 1.2 | Large girth | `Girth.high_girth` ([GirthComplete](../MRCN/GirthComplete.lean))<br>`Girth.fixed_girth` ([GirthComplete](../MRCN/GirthComplete.lean))<br>`Girth.high_girth_real` ([GirthComplete](../MRCN/GirthComplete.lean)) | Girth at least N^(1/2−ε) for every rational ε > 0, and girth at least g for every fixed g. The class itself is decided in polynomial time. The third theorem covers every real ε: hardness as stated, and membership for inputs that lie in the class. **Cited:** as in 1.1. |
| Theorem 1.3 | Cubic and subcubic graphs | `Num.class_complete` ([ClassTape](../MRCN/ClassTape.lean))<br>`Num.scheme_tape` ([CubicTape](../MRCN/CubicTape.lean)) | The first theorem is the exact statement, for connected cubic graphs (d = 1) and for the class with two vertices of degree two (d = 0). The verifier tests the class. The second one turns an approximate optimum, at a fixed accuracy, into a decision of the 3SAT gap problem. That this excludes an approximation scheme unless P = NP is the usual last step and is not stated in Lean. **Cited:** 3SAT is NP-complete, and its gap version with bounded occurrences is NP-hard. |
| Theorem 1.4 | Strict separation | `Example.Witness.separation` ([CurveDrawing](../MRCN/CurveDrawing.lean))<br>`Example.Witness.class_separation` ([CurveDrawing](../MRCN/CurveDrawing.lean)) | No cited input. The graph has 1,164 vertices and 41,597 edges, and both gaps are at least 104. The second theorem gives the gap for every class of drawings that contains the x-monotone disk drawings. |
| Theorem 1.5 | Precision of near-optimal drawings | `Precision.unweighted` ([Unweighted](../MRCN/Unweighted.lean))<br>`Precision.weighted` ([Weighted](../MRCN/Weighted.lean))<br>`Template.same_families` ([PrecisionFamilies](../MRCN/PrecisionFamilies.lean)) | No cited input. Finite form with explicit constants instead of c and c′. The last theorem uses one pair of graph families for 1.5 and 7.5. |

## 3. NP-completeness and hardness of approximation

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Proposition 3.1 | Order-type characterization | `Disk.curve_optimum` ([CurveOptimum](../MRCN/CurveOptimum.lean)) | For drawings in a disk with arbitrary supporting curves. The proof differs from the paper and does not use the extension theorem for pseudoline arrangements. |
| Lemma 3.2 | Crossing criterion | `Disk.Curve.crossing` ([CurveSides](../MRCN/CurveSides.lean))<br>`Disk.Curve.parallel` ([CurveSides](../MRCN/CurveSides.lean))<br>`Disk.Configuration.criterion_count` ([ConfigurationCount](../MRCN/ConfigurationCount.lean)) | The first two theorems are part (i), the third is part (ii). |
| Corollary 3.3 | NP membership | `Num.curve_np` ([CertTape](../MRCN/CertTape.lean)) | For every bit string. NP is defined by a polynomial-time Turing machine that checks certificates of polynomial length. |
| Proposition 3.4 | Star separator | `Split.star_interval` ([Star](../MRCN/Star.lean))<br>`Split.star_recover` ([Star](../MRCN/Star.lean)) | For every drawing model given by its sets of crossing pairs. With 3.1 this includes disk drawings. |
| Corollary 3.5 | Approximating the crossing count | `Num.star_tape` ([StarTape](../MRCN/StarTape.lean))<br>`Num.star_gap_tape` ([StarTape](../MRCN/StarTape.lean)) | The reduction runs on a Turing machine. The last step, comparing the approximate value with a fixed rational number, does not. **Cited:** the MaxCut gap on simple graphs, from peer-reviewed work for every ratio above 16/17, and from a preprint for every ratio above the Goemans–Williamson constant. |
| Lemma 3.6 | Cubic separator | `Split.Band.separator` ([Separator](../MRCN/Separator.lean))<br>`Split.Band.structure_both` ([Separator](../MRCN/Separator.lean)) | The bounds, and the degrees and connectedness of both outputs. |
| Theorem 3.7 | Planar bipartite graphs | `Num.planar_tape` ([PlanarTape](../MRCN/PlanarTape.lean)) | One output for the three models, with its graph class: simple, connected, bipartite, planar, treedepth at most five, treewidth exactly two. The class is stated for yes instances with at least one arc; for all other inputs, which are no instances or have no arcs, only the threshold is stated. Membership is the general statement `Num.curve_np` (or `Num.convex_np`), without a test for the class. **Cited:** feedback arc set is NP-hard. |

## 4. Encoding sides of lines as crossings

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Lemma 4.1 | Candidate decoder | `decode` ([Row](../MRCN/Row.lean))<br>`extract` ([Dense](../MRCN/Dense.lean)) |  |
| Lemma 4.2 | Absolute core bounds | `Encoding.core_bounds` ([EncodingLemmas](../MRCN/EncodingLemmas.lean))<br>`Encoding.convex_attains` ([EncodingLemmas](../MRCN/EncodingLemmas.lean)) |  |
| Lemma 4.3 | Finite convex chain | `Plane.AffinePlane.Orientation.convex_chain` ([ConvexChain](../MRCN/ConvexChain.lean)) | For every topological affine plane. The proof of 4.5 in Lean does not use it. |
| Lemma 4.4 | Finite window and endpoint caps | `Plane.AffinePlane.window` ([PlaneWindow](../MRCN/PlaneWindow.lean)) | For every topological affine plane. The proof of 4.5 in Lean does not use it. |
| Lemma 4.5 | Bipolar completeness placement | `Strip.construct` ([Placement](../MRCN/Placement.lean))<br>`Dense.Realization.completeness` ([CurveCompleteness](../MRCN/CurveCompleteness.lean))<br>`Dense.Realization.maximum` ([CurveCompleteness](../MRCN/CurveCompleteness.lean)) | The first theorem is the straight-line case, the others are the pseudolinear case in a disk. Different proof. |
| Lemma 4.6 | Halfplane deficit | `Encoding.halfplane_deficit` ([EncodingLemmas](../MRCN/EncodingLemmas.lean)) |  |
| Lemma 4.7 | Pair charging | `pair_charge` ([Layers](../MRCN/Layers.lean)) |  |
| Lemma 4.8 | Defect budget | `Encoding.score_upper` ([EncodingLemmas](../MRCN/EncodingLemmas.lean))<br>`Encoding.bad_budget` ([EncodingLemmas](../MRCN/EncodingLemmas.lean)) |  |
| Corollary 4.9 | Candidate gap | `Encoding.candidate_gap` ([EncodingLemmas](../MRCN/EncodingLemmas.lean))<br>`Encoding.default_size` ([EncodingLemmas](../MRCN/EncodingLemmas.lean)) |  |
| Proposition 4.10 | Dense bipolar sidedness encoding | `Graph.encoding` ([Proper](../MRCN/Proper.lean))<br>`Graph.vertex_size` ([Reduction](../MRCN/Reduction.lean))<br>`Graph.edge_size` ([Reduction](../MRCN/Reduction.lean)) | The time to encode a general partial specification is **not formalized**. For the specifications that come from wiring diagrams it is part of 1.1. |

## 5. ∃ℝ-completeness and separation from the pseudolinear maximum

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Proposition 5.1 | Cell signs determine stretchability | `ETR.stretchable_cells` ([HardnessSources](../MRCN/HardnessSources.lean))<br>`ETR.stretchable_local` ([HardnessSources](../MRCN/HardnessSources.lean)) | For wiring diagrams. |
| Lemma 5.2 | Membership in ∃ℝ | `Num.writer_tape` ([FormulaTape](../MRCN/FormulaTape.lean)) | A polynomial-time Turing machine writes the existential sentence. ∃ℝ is represented by the language of true existential sentences, `ETR.etrLanguage`. |
| Lemma 5.3 | Computable bipolarization of a wiring diagram | `Num.table_tape` ([TableTape](../MRCN/TableTape.lean)) | On a polynomial-time Turing machine. |
| Corollary 5.4 | Weighted graphs | `Num.weighted_tape` ([WeightTape](../MRCN/WeightTape.lean)) | **Cited:** as in 1.1. |
| Corollary 5.5 | Explicit promise gap | `ETR.promise_gap` ([PromiseGap](../MRCN/PromiseGap.lean)) | On the output of the reduction for 1.1, with the gap 2R² + 3R + 1. **Cited:** as in 1.1. |
| Lemma 5.6 | Sparse obstruction | `Sparse.obstruction` ([SparseSigns](../MRCN/SparseSigns.lean)) | Realized by eight x-monotone curves, every two of which cross once, and by no straight lines. |

## 6. A polynomial-time approximation algorithm via convex drawings

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Proposition 6.1 | Convex drawings keep half the crossings | `Disk.CurveDrawing.folding` ([CurveOptimum](../MRCN/CurveOptimum.lean)) | Also with nonnegative weights. |
| Proposition 6.2 | An 11/25-approximation algorithm | `Split.OneCutEntry.large_curve` ([OneCutEntry](../MRCN/OneCutEntry.lean))<br>`Split.OneCutEntry.small_curve` ([OneCutEntry](../MRCN/OneCutEntry.lean))<br>`Split.OneCutEntry.run_cost` ([OneCutEntry](../MRCN/OneCutEntry.lean)) | The bound 11/25 on the expected score is checked. The graph is simple and unweighted, and the input lists its vertices explicitly. Below 10^13 edges the algorithm searches all orders of the nonisolated vertices and appends the isolated ones afterward, and the factor is one half. The guarantee of the cut algorithm (0.878) is a **hypothesis**, `Split.Mass.CutOracle`, and the algorithm may be randomized. Running time is a declared step count, not a Turing machine. |

## 7. Coordinate precision: upper and lower bounds

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Proposition 7.1 | Universal coordinate upper bound | `Sample.universal` ([UniversalGrid](../MRCN/UniversalGrid.lean))<br>`Sample.threshold` ([UniversalGrid](../MRCN/UniversalGrid.lean)) | Coordinates of at most 2^(2^(30N)). Also with weights. |
| Lemma 7.2 | Coordinate height controls line-arrangement span | `Height.span_ratio` ([Height](../MRCN/Height.lean)) | Stated for every pair of distances. The bound on the span follows at once. |
| Lemma 7.3 | Arithmetic source surviving row erasures | `Model.atlas` ([Simultaneous](../MRCN/Simultaneous.lean))<br>`Slots.layout` ([Register](../MRCN/Register.lean))<br>`Slots.linear` ([Slots](../MRCN/Slots.lean))<br>`Record.read_layout` ([Layout](../MRCN/Layout.lean)) | **Narrower than in the paper.** This is the version needed for the coordinate lower bounds, with a different table of signs. Every retained line must pass through two rational points of bounded height (`Cells.Backed`). In the graph applications these two points are vertices of the drawing. The global estimate, `Record.read_layout`, assumes that the deleted vertices have total cost less than r = 2^h, and it bounds the last recovered value by a product of two ratios of distances between intersection points. The path comes from 7.4. For 7.5, where the deleted cost may exceed r, Lean instead applies a local estimate along a surviving path in a band of levels (`Bypass.local_bits` and `Bypass.all_bands` in [BandBits](../MRCN/BandBits.lean)). The general conclusion of the paper, on the span of arbitrary retained lines, is **not stated**. |
| Lemma 7.4 | A binary tree with bypasses | `Bypass.vertex_count` ([Bypass](../MRCN/Bypass.lean))<br>`Bypass.ordered` ([Bypass](../MRCN/Bypass.lean))<br>`Bypass.predecessors` ([Bypass](../MRCN/Bypass.lean))<br>`Bypass.mass` ([Bypass](../MRCN/Bypass.lean))<br>`Bypass.linear_sqrt` ([Precision](../MRCN/Precision.lean))<br>`Bypass.survive` ([Bypass](../MRCN/Bypass.lean)) | The sum of square roots is at most 8r. |
| Theorem 7.5 | Precision at intermediate accuracies | `Template.same_families` ([PrecisionFamilies](../MRCN/PrecisionFamilies.lean))<br>`Template.intermediate` ([Tradeoff](../MRCN/Tradeoff.lean)) | Finite form with explicit constants. |

## Appendices

| Paper | Subject | Lean | Remarks |
|---|---|---|---|
| Lemma A.1 | Four-cell intersection gate | `Gate.four_cell` ([Gate](../MRCN/Gate.lean)) | The quadrilateral is given by its four corners. |
| Lemma B.1 | Preserving crossings on a polynomial grid | `Lattice.short_grid` ([ShortGrid](../MRCN/ShortGrid.lean))<br>`Lattice.short_grid_scores` ([ShortGrid](../MRCN/ShortGrid.lean)) |  |
| Proposition C.1 | Weighted row deficits | `Weighted.row_deficit` ([RowDeficit](../MRCN/RowDeficit.lean))<br>`Weighted.compact_sharp` ([RowDeficit](../MRCN/RowDeficit.lean)) | The time to compute the graph from a general specification is **not formalized**. For the specifications used in C.3 it is part of C.3. |
| Lemma C.2 | Bounded incidence | `Num.Spec.bounded_tape` ([BoundedTape](../MRCN/BoundedTape.lean))<br>`Incidence.Bounded.bounded_incidence` ([BoundedRead](../MRCN/BoundedRead.lean)) | On a polynomial-time Turing machine. The copies form a chain, not a binary tree, with the same bounds. |
| Corollary C.3 | Weighted graphs of maximum degree 18 | `Machines.Wire.tape_reduction` ([WiringClose](../MRCN/WiringClose.lean))<br>`WeightedBounded.weighted_bounded` ([WeightedBounded](../MRCN/WeightedBounded.lean))<br>`WeightedBounded.threshold_iff` ([WeightedBounded](../MRCN/WeightedBounded.lean))<br>`WeightedBounded.precision_relative` ([BoundedPrecision](../MRCN/BoundedPrecision.lean)) | The bounds, maximum degree 18 and weights in {1, …, 13, W} with W at most 2601N² + 1, are proved for the **outputs of the reduction**. A test of whether an arbitrary input satisfies them is **not formalized**; the paper has one in its proof. Membership in ∃ℝ without the test is `Num.weighted_tape` (5.4). **Cited:** as in 1.1. |
| Lemma C.4 | Odd paths | `Girth.path_le` ([GirthBound](../MRCN/GirthBound.lean))<br>`Girth.ends_opp` ([GirthBound](../MRCN/GirthBound.lean)) |  |
| Lemma E.1 | From 3SAT to cubic MaxCut | `Split.Sat.Formula.exact` ([SatCubic](../MRCN/SatCubic.lean))<br>`Split.Sat.Formula.gap` ([SatCubic](../MRCN/SatCubic.lean))<br>`Split.Sat.Formula.simple` ([SatCubic](../MRCN/SatCubic.lean))<br>`Split.Sat.Formula.cubic` ([SatCubic](../MRCN/SatCubic.lean))<br>`Split.Sat.Formula.edges_card` ([SatCubic](../MRCN/SatCubic.lean)) | Polynomial time is part of 1.3. |

## Statements in the running text

| Claim | Lean |
|---|---|
| Section 1 and Appendix B: half the pseudolinear optimum on a polynomial grid | `Disk.half_grid` ([HalfGrid](../MRCN/HalfGrid.lean)) |
| Section 8: the pseudolinear optimum is at most twice the convex one | `Split.half_abstract` ([OrderSweep](../MRCN/OrderSweep.lean)) |
| After C.3: relative tolerance at maximum degree 18 with varying weights | `Branch.degree_tolerance` ([DegreeTolerance](../MRCN/DegreeTolerance.lean)) |

Other remarks outside the numbered statements are not formalized.

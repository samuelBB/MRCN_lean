import MRCN

/-! # The results of the paper

Each theorem is followed by the axioms that it uses. `docs/RESULTS.md` has remarks on every
statement. Run `lake env lean Results.lean` after `lake build`. -/

open MRCN

/-! ## Introduction -/

-- Theorem 1.1: ∃ℝ-completeness
#check @MRCN.Num.straight_tape
#print axioms MRCN.Num.straight_tape

-- Theorem 1.2: Large girth
#check @MRCN.Girth.high_girth
#print axioms MRCN.Girth.high_girth
#check @MRCN.Girth.fixed_girth
#print axioms MRCN.Girth.fixed_girth
#check @MRCN.Girth.high_girth_real
#print axioms MRCN.Girth.high_girth_real

-- Theorem 1.3: Cubic and subcubic graphs
#check @MRCN.Num.class_complete
#print axioms MRCN.Num.class_complete
#check @MRCN.Num.scheme_tape
#print axioms MRCN.Num.scheme_tape

-- Theorem 1.4: Strict separation
#check @MRCN.Example.Witness.separation
#print axioms MRCN.Example.Witness.separation
#check @MRCN.Example.Witness.class_separation
#print axioms MRCN.Example.Witness.class_separation

-- Theorem 1.5: Precision of near-optimal drawings
#check @MRCN.Precision.unweighted
#print axioms MRCN.Precision.unweighted
#check @MRCN.Precision.weighted
#print axioms MRCN.Precision.weighted
#check @MRCN.Template.same_families
#print axioms MRCN.Template.same_families

/-! ## Membership in ∃ℝ -/

-- Lemma 5.2: Membership in ∃ℝ
#check @MRCN.Num.writer_tape
#print axioms MRCN.Num.writer_tape

/-! ## NP-completeness and approximation -/

-- Proposition 3.1: Order-type characterization
#check @MRCN.Split.Pseudolinear.Disk.curve_optimum
#print axioms MRCN.Split.Pseudolinear.Disk.curve_optimum

-- Lemma 3.2: Crossing criterion
#check @MRCN.Split.Pseudolinear.Disk.Curve.crossing
#print axioms MRCN.Split.Pseudolinear.Disk.Curve.crossing
#check @MRCN.Split.Pseudolinear.Disk.Curve.parallel
#print axioms MRCN.Split.Pseudolinear.Disk.Curve.parallel
#check @MRCN.Split.Pseudolinear.Disk.Configuration.criterion_count
#print axioms MRCN.Split.Pseudolinear.Disk.Configuration.criterion_count

-- Corollary 3.3: NP membership
#check @MRCN.Num.curve_np
#print axioms MRCN.Num.curve_np

-- Proposition 3.4: Star separator
#check @MRCN.Split.star_interval
#print axioms MRCN.Split.star_interval
#check @MRCN.Split.star_recover
#print axioms MRCN.Split.star_recover

-- Corollary 3.5: Approximating the crossing count
#check @MRCN.Num.star_tape
#print axioms MRCN.Num.star_tape
#check @MRCN.Num.star_gap_tape
#print axioms MRCN.Num.star_gap_tape

-- Lemma 3.6: Cubic separator
#check @MRCN.Split.Band.separator
#print axioms MRCN.Split.Band.separator
#check @MRCN.Split.Band.structure_both
#print axioms MRCN.Split.Band.structure_both

-- Proposition 6.1: Convex drawings keep half the crossings
#check @MRCN.Split.Pseudolinear.Disk.CurveDrawing.folding
#print axioms MRCN.Split.Pseudolinear.Disk.CurveDrawing.folding

-- Proposition 6.2: An 11/25-approximation algorithm
#check @MRCN.Split.OneCutEntry.large_curve
#print axioms MRCN.Split.OneCutEntry.large_curve
#check @MRCN.Split.OneCutEntry.small_curve
#print axioms MRCN.Split.OneCutEntry.small_curve
#check @MRCN.Split.OneCutEntry.run_cost
#print axioms MRCN.Split.OneCutEntry.run_cost

-- Theorem 3.7: Planar bipartite graphs
#check @MRCN.Num.planar_tape
#print axioms MRCN.Num.planar_tape

/-! ## Encoding sides of lines as crossings -/

-- Lemma 4.1: Candidate decoder
#check @MRCN.decode
#print axioms MRCN.decode
#check @MRCN.extract
#print axioms MRCN.extract

-- Lemma 4.2: Absolute core bounds
#check @MRCN.Encoding.core_bounds
#print axioms MRCN.Encoding.core_bounds
#check @MRCN.Encoding.convex_attains
#print axioms MRCN.Encoding.convex_attains

-- Lemma 4.3: Finite convex chain
#check @MRCN.Plane.AffinePlane.Orientation.convex_chain
#print axioms MRCN.Plane.AffinePlane.Orientation.convex_chain

-- Lemma 4.4: Finite window and endpoint caps
#check @MRCN.Plane.AffinePlane.window
#print axioms MRCN.Plane.AffinePlane.window

-- Lemma 4.5: Bipolar completeness placement
#check @MRCN.Strip.construct
#print axioms MRCN.Strip.construct
#check @MRCN.Dense.Realization.completeness
#print axioms MRCN.Dense.Realization.completeness
#check @MRCN.Dense.Realization.maximum
#print axioms MRCN.Dense.Realization.maximum

-- Lemma 4.6: Halfplane deficit
#check @MRCN.Encoding.halfplane_deficit
#print axioms MRCN.Encoding.halfplane_deficit

-- Lemma 4.7: Pair charging
#check @MRCN.pair_charge
#print axioms MRCN.pair_charge

-- Lemma 4.8: Defect budget
#check @MRCN.Encoding.score_upper
#print axioms MRCN.Encoding.score_upper
#check @MRCN.Encoding.bad_budget
#print axioms MRCN.Encoding.bad_budget

-- Corollary 4.9: Candidate gap
#check @MRCN.Encoding.candidate_gap
#print axioms MRCN.Encoding.candidate_gap
#check @MRCN.Encoding.default_size
#print axioms MRCN.Encoding.default_size

-- Proposition 4.10: Dense bipolar sidedness encoding
#check @MRCN.Graph.encoding
#print axioms MRCN.Graph.encoding
#check @MRCN.Graph.vertex_size
#print axioms MRCN.Graph.vertex_size
#check @MRCN.Graph.edge_size
#print axioms MRCN.Graph.edge_size

/-! ## ∃ℝ-completeness and separation -/

-- Proposition 5.1: Cell signs determine stretchability
#check @MRCN.ETR.stretchable_cells
#print axioms MRCN.ETR.stretchable_cells
#check @MRCN.ETR.stretchable_local
#print axioms MRCN.ETR.stretchable_local

-- Lemma 5.3: Computable bipolarization of a wiring diagram
#check @MRCN.Num.table_tape
#print axioms MRCN.Num.table_tape

-- Corollary 5.4: Weighted graphs
#check @MRCN.Num.weighted_tape
#print axioms MRCN.Num.weighted_tape

-- Corollary 5.5: Explicit promise gap
#check @MRCN.ETR.promise_gap
#print axioms MRCN.ETR.promise_gap

-- Lemma 5.6: Sparse obstruction
#check @MRCN.Sparse.obstruction
#print axioms MRCN.Sparse.obstruction

/-! ## Coordinate precision: upper bound and arrangement span -/

-- Proposition 7.1: Universal coordinate upper bound
#check @MRCN.Sample.universal
#print axioms MRCN.Sample.universal
#check @MRCN.Sample.threshold
#print axioms MRCN.Sample.threshold

-- Lemma 7.2: Coordinate height controls line-arrangement span
#check @MRCN.Height.span_ratio
#print axioms MRCN.Height.span_ratio

/-! ## Coordinate precision: lower bounds -/

-- Lemma 7.3: Arithmetic source surviving row erasures
#check @MRCN.Model.atlas
#print axioms MRCN.Model.atlas
#check @MRCN.Slots.layout
#print axioms MRCN.Slots.layout
#check @MRCN.Slots.linear
#print axioms MRCN.Slots.linear
#check @MRCN.Record.read_layout
#print axioms MRCN.Record.read_layout

-- Lemma 7.4: A binary tree with bypasses
#check @MRCN.Bypass.vertex_count
#print axioms MRCN.Bypass.vertex_count
#check @MRCN.Bypass.ordered
#print axioms MRCN.Bypass.ordered
#check @MRCN.Bypass.predecessors
#print axioms MRCN.Bypass.predecessors
#check @MRCN.Bypass.mass
#print axioms MRCN.Bypass.mass
#check @MRCN.Bypass.linear_sqrt
#print axioms MRCN.Bypass.linear_sqrt
#check @MRCN.Bypass.survive
#print axioms MRCN.Bypass.survive

-- Theorem 7.5: Precision at intermediate accuracies
#check @MRCN.Template.same_families
#print axioms MRCN.Template.same_families
#check @MRCN.Template.intermediate
#print axioms MRCN.Template.intermediate

/-! ## Appendices -/

-- Lemma A.1: Four-cell intersection gate
#check @MRCN.Gate.four_cell
#print axioms MRCN.Gate.four_cell

-- Lemma B.1: Preserving crossings on a polynomial grid
#check @MRCN.Lattice.short_grid
#print axioms MRCN.Lattice.short_grid
#check @MRCN.Lattice.short_grid_scores
#print axioms MRCN.Lattice.short_grid_scores

-- Proposition C.1: Weighted row deficits
#check @MRCN.Weighted.row_deficit
#print axioms MRCN.Weighted.row_deficit
#check @MRCN.Weighted.compact_sharp
#print axioms MRCN.Weighted.compact_sharp

-- Lemma C.2: Bounded incidence
#check @MRCN.Num.Spec.bounded_tape
#print axioms MRCN.Num.Spec.bounded_tape
#check @MRCN.Incidence.Bounded.bounded_incidence
#print axioms MRCN.Incidence.Bounded.bounded_incidence

-- Corollary C.3: Weighted graphs of maximum degree 18
#check @MRCN.Machines.Wire.tape_reduction
#print axioms MRCN.Machines.Wire.tape_reduction
#check @MRCN.WeightedBounded.weighted_bounded
#print axioms MRCN.WeightedBounded.weighted_bounded
#check @MRCN.WeightedBounded.threshold_iff
#print axioms MRCN.WeightedBounded.threshold_iff
#check @MRCN.WeightedBounded.precision_relative
#print axioms MRCN.WeightedBounded.precision_relative

-- Lemma C.4: Odd paths
#check @MRCN.Girth.path_le
#print axioms MRCN.Girth.path_le
#check @MRCN.Girth.ends_opp
#print axioms MRCN.Girth.ends_opp

-- Lemma E.1: From 3SAT to cubic MaxCut
#check @MRCN.Split.Sat.Formula.exact
#print axioms MRCN.Split.Sat.Formula.exact
#check @MRCN.Split.Sat.Formula.gap
#print axioms MRCN.Split.Sat.Formula.gap
#check @MRCN.Split.Sat.Formula.simple
#print axioms MRCN.Split.Sat.Formula.simple
#check @MRCN.Split.Sat.Formula.cubic
#print axioms MRCN.Split.Sat.Formula.cubic
#check @MRCN.Split.Sat.Formula.edges_card
#print axioms MRCN.Split.Sat.Formula.edges_card

/-! ## Statements in the running text -/

-- Section 1 and Appendix B: half the pseudolinear optimum on a polynomial grid
#check @MRCN.Split.Pseudolinear.Disk.half_grid
#print axioms MRCN.Split.Pseudolinear.Disk.half_grid

-- Section 8: the pseudolinear optimum is at most twice the convex one
#check @MRCN.Split.half_abstract
#print axioms MRCN.Split.half_abstract

-- After C.3: relative tolerance at maximum degree 18 with varying weights
#check @MRCN.Branch.degree_tolerance
#print axioms MRCN.Branch.degree_tolerance

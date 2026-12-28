# Definitions to read

Lean checks that the theorems follow from the definitions. A reader has to check that the definitions say what the paper means. These are the ones that the main theorems rest on. Files are in `MRCN/`.

## Drawings (Theorems 1.1 and 1.4, Proposition 3.1)

| Definition | File | Question |
|---|---|---|
| `Graph.Proper` | Proper.lean | Do the two open segments meet, with directions that are not parallel? |
| `Graph.Simple` | Reduction.lean | Is this a simple graph, given by its list of edges? |
| `Precision.crossings`, `Graph.properCount` | Unweighted.lean, Proper.lean | Is each crossing pair of edges counted once? |
| `Split.straight`, `Split.convex`, `Split.opt` | StraightCuts.lean, CutModel.lean | Are these the straight-line and convex maxima? |
| `Disk.Curve`, `Disk.Curve.Once`, `Disk.CurveDrawing`, `Disk.curveScores` | CurveDrawing.lean | Is this the definition of a pseudolinear drawing in Section 2 of the paper? |
| `Split.Turns`, `Split.Turns.Acyclic`, `Split.abstractOrders`, `Split.realOrders` | PathParity.lean, OrderAcyclic.lean, OrderMaximum.lean | Is this an acyclic abstract order type of rank three? |

## Problems and complexity classes (Theorems 1.1 to 1.3, Sections 3 and 5, Appendix C)

| Definition | File | Question |
|---|---|---|
| `Raw.Diagram`, `Raw.Stretch` | WiringSnap.lean, WiringStretch.lean | Is this a simple wiring diagram, and a straight-line realization of it? |
| `ETR.Stretchable`, `Incidence.Wiring.stretchLanguage` | ETRHardness.lean, WiringLanguage.lean | Is this simple stretchability as in the literature? **The hardness in 1.1 and 1.2 rests on it** |
| `DenseOut.graphBits`, `DenseOut.Plain`, `StarOut.crossLanguage` | DenseOutput.lean, StarOutput.lean | Is this the question "given G and K, is the maximum at least K"? |
| `Split.curveLanguage` | CurveLanguage.lean | The same for pseudolinear drawings |
| `Machines.Tapes.Machine`, `Num.PolyTime` | StackTape.lean, NumberTape.lean | Is this one multitape Turing machine for all inputs, with a polynomial step bound? |
| `Num.PolyDecides`, `Num.NPTime`, `Num.SatHard` | NumberNP.lean, CompleteTape.lean | Are these P, NP and NP-hardness? |
| `ETR.Poly`, `ETR.Form`, `ETR.Holds`, `ETR.etrLanguage` | ETRMembership.lean, FormulaCode.lean | Are these the true existential sentences over the reals with integer coefficients? |
| `Girth.Girthy`, `Girth.nearRoot`, `Girth.Complete` | GirthComplete.lean | Is this the class in Theorem 1.2, and completeness for it? |
| `Num.cubicClass`, `Split.ConnectedCubic`, `Split.TwoShort` | ClassTape.lean, ThreeModels.lean | Are these the two classes in Theorem 1.3? |
| `Planar.Shape`, `PlanarOut.fasLanguage` | PlanarClass.lean, PlanarOutput.lean | Are these the class and the source problem in Theorem 3.7? |
| `Incidence.Compute.Output.Bounded` | IncidenceOutput.lean | Are these the bounds on degrees and weights in Corollary C.3? They are proved for outputs of the reduction, not tested on arbitrary inputs |
| `Split.Sat.satYes`, `Split.Sat.satNo` | SatProgram.lean | Are these the two sides of the 3SAT gap problem? |

An encoded graph gives the number of vertices in binary, followed by the list of edges. A short input can therefore have very many isolated vertices. They do not affect crossings. For the algorithm in Proposition 6.2, which returns a vertex order, the input lists the vertices explicitly (`Split.Encoded.Input`).

## Precision and approximation (Theorems 1.5 and 7.5, Proposition 6.2)

| Definition | File | Question |
|---|---|---|
| `Record.Grid` | DrawingBits.lean | Is every coordinate a quotient of integers of absolute value at most 2^b? |
| `Cells.Backed`, `Record.Decoded` | Supports.lean, Sheet.lean | Does each retained line pass through two rational points of bounded height? Lemma 7.3 is proved for such lines only |
| `Template.close`, `Template.Trade`, `Template.Profile` | Tradeoff.lean, PrecisionFamilies.lean | Do these express the ranges of relative error in 1.5 and 7.5? |
| `Split.Mass.CutOracle` | CutOracle.lean | Is this the guarantee of the cut algorithm? |

## Topological affine planes (Lemmas 4.3 and 4.4)

| Definition | File | Question |
|---|---|---|
| `Plane.AffinePlane` | TopPlane.lean | Are these the axioms of a topological affine plane whose lines are copies of the real line? `Plane.Euclid.plane` in PlaneEuclid.lean shows that the Euclidean plane is one |

`Disk` stands for the namespace `MRCN.Split.Pseudolinear.Disk`, and `Raw` for `MRCN.Arrangement.Sweep.Raw`. All other names are in `MRCN`.

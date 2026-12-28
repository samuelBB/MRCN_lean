# Cited inputs

Lean proves the reductions. It does not prove that the problems they start from are hard. This page lists those problems, the form in which Lean uses them, and the source.

| Used for | Problem in Lean | Source |
|---|---|---|
| 1.1, 1.2, 5.4, 5.5, C.3 | `stretchLanguage`: is a wiring diagram stretchable? | Simple stretchability is ∃ℝ-complete: Schaefer 2010, Section 2. Matoušek 2014 (arXiv 1406.2636), Section 4, has a proof. Schaefer, Cardinal and Miltzow (arXiv 2407.18006), problem CG9, allows a wiring diagram as input |
| 1.3, exact part | `Split.Sat.satYes`: is a formula with three literals per clause satisfiable? | Cook, Levin, Karp |
| 1.3, approximation part | `Split.Sat.satYes` against `Split.Sat.satNo b q`: is the formula satisfiable, or does every assignment violate at least one clause in q? Every variable occurs at most b times | Feige 1998, Proposition 2.1.2, for 3CNF-5 formulas. There b = 5, and any integer q ≥ 1/ε works |
| 3.5 | A MaxCut gap on simple unweighted graphs: maximum cut at least hi·Q, or at most lo·Q, with lo < ρ·hi | For every ρ above 16/17: Håstad 2001, Theorem 8.2, transferred to simple unweighted graphs by Crescenzi, Silvestri and Trevisan 2001, Theorem 14. For every ρ above the Goemans–Williamson constant: OpenAI preprint, September 2026, [result 102](https://github.com/openai/math/blob/main/lean/docs/102.md) |
| 3.7 | `PlanarOut.fasLanguage`: can a digraph without loops be made acyclic by deleting at most k arcs? | Karp 1972. The version for tournaments (Alon 2006; Charbit, Thomassé and Yeo 2007, Theorem 2) also suffices |
| 6.2 | `Split.Mass.CutOracle`, a hypothesis of the theorem: a randomized algorithm whose expected cut is at least 0.878 times the maximum, on every set of edges of the input graph | Goemans and Williamson 1995. Deterministic versions: Mahajan and Ramesh 1999; Giliberti and Harris 2025 (arXiv 2411.18028) |

## Remarks

**Stretchability.** The input of `stretchLanguage` is the initial order of the wires and the list of adjacent exchanges, one for each pair of wires. A diagram counts as stretchable when straight lines realize it up to reordering of independent exchanges. `ETR.stretchable_local` proves that this is the same as having the prescribed order of crossings along every line, and `ETR.stretchable_cells` that it is the same as realizing all cell signs. If the source uses these local orders as input, turning them into a list of exchanges is part of the cited hardness.

**Scale in the MaxCut gap.** The integer Q for ratios above 16/17 comes from the constructions in the two sources. Håstad replaces each equation by a weighted gadget whose best cut is 8 or 9 when the equation holds and one less when it fails. Complementing all variables if necessary, the second kind accounts for at most half of the equations. Relative to the sum of these values, the maximum cut is at least 1 − η in the first case and at most 16/17 + η in the second, for any fixed η > 0. The transfer to simple graphs multiplies the maximum cut by a common computable factor, up to a relative error that can be made arbitrarily small. Q is the sum times that factor.

**Feedback arc set.** The Lean problem allows opposite arcs and repeated arcs, and asks for at most one more vertex than arcs. Hardness of the general problem carries over: joining components by single arcs creates no cycle, and a connected digraph meets the size condition. Every nonempty tournament meets it as well.

**Pseudolinear drawings.** `Disk.CurveDrawing` agrees with the definition in Section 2 of the paper. The curves of two edges have different pairs of ends and exactly one common interior point, or the same pair of ends and no common interior point. Neither definition asks that the curves cross at the common point. `Disk.Curve.crossing` proves that they do: each curve passes there from one side of the other to the opposite side. The theorem is stated for one order of the two curves, and exchanging them gives the other.

**Extension of pseudoline arrangements.** The paper cites the theorem of Goodman, Pollack, Wenger and Zamfirescu 1994 in its proof of Proposition 3.1. The Lean proof does not need it. Some modules state it as a hypothesis with a name, `ExtensionTheorem`, for a second version of the results. No theorem in [RESULTS.md](RESULTS.md) depends on it.

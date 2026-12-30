# Maximum rectilinear and pseudolinear crossing numbers in Lean

Lean 4 proofs for the paper

> Sammy Bald, *Maximum Rectilinear and Pseudolinear Crossing Numbers: Complexity, Separation, and Coordinate Bounds*. [arXiv:2612.47140](https://arxiv.org/abs/2612.47140), 2026.

The paper asks how many pairs of edges of a graph can cross when the edges are straight segments, or arcs of a pseudoline arrangement. This repository has a Lean 4 counterpart, with Mathlib, for each of its numbered results. In a few places the Lean version covers less, see *Scope of verification* below. Hardness results that the paper takes from the literature are cited here too, not proved.

## Main results

| Paper | In words | Lean |
|---|---|---|
| Theorem 1.1 | Maximizing crossings in straight-line drawings is ∃ℝ-complete | `Num.straight_tape` ([FormulaTape](MRCN/FormulaTape.lean)) |
| Theorem 1.2 | This stays true on connected 2-degenerate graphs of girth at least N^(1/2−ε), for every rational ε > 0 | `Girth.high_girth` ([GirthComplete](MRCN/GirthComplete.lean)) |
| Theorem 1.3 | On connected cubic graphs the convex and pseudolinear problems are NP-complete and the straight-line problem is NP-hard. Approximation within some constant factor is hard too | `Num.class_complete` ([ClassTape](MRCN/ClassTape.lean))<br>`Num.scheme_tape` ([CubicTape](MRCN/CubicTape.lean)) |
| Theorem 1.4 | A graph with 1,164 vertices whose pseudolinear maximum exceeds its straight-line maximum by at least 104 | `Example.Witness.separation` ([CurveDrawing](MRCN/CurveDrawing.lean)) |
| Theorem 1.5 | Graphs for which every near-optimal straight-line drawing needs coordinates with exponentially many bits | `Precision.unweighted` ([Unweighted](MRCN/Unweighted.lean))<br>`Precision.weighted` ([Weighted](MRCN/Weighted.lean)) |
| Proposition 3.1 | The pseudolinear maximum equals the maximum over abstract order types | `Disk.curve_optimum` ([CurveOptimum](MRCN/CurveOptimum.lean)) |

[docs/RESULTS.md](docs/RESULTS.md) lists all 42 numbered statements of the paper with their Lean names, and says where a Lean statement differs from the printed one. [Results.lean](Results.lean) has Lean print each of these theorems and the axioms it uses. The output is in [verification/results.txt](verification/results.txt).

## What is assumed

- **No axioms beyond the usual ones.** Every theorem uses at most `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no added axiom and no `native_decide`.
- **Hardness of the source problems is cited.** Lean proves the reductions. That stretchability, 3SAT, the MaxCut gap problem and feedback arc set are hard is taken from the literature. [docs/CITED_INPUTS.md](docs/CITED_INPUTS.md) states each input next to its source.
- **Complexity classes are defined here,** because Mathlib has none. Polynomial time means a deterministic multitape Turing machine with a polynomial step bound. NP and ∃ℝ are built on it.

## Scope of verification

In these places Lean covers less than the paper:

- **Approximation algorithm (Proposition 6.2).** The guarantee of the cut algorithm is a hypothesis, and the running time is a declared step count.
- **Repeated squaring (Lemma 7.3).** Lean proves the version needed for the coordinate lower bounds, with a different table of signs. Every retained line passes through two rational points of bounded height. In the graph applications these two points are vertices of the drawing. The global estimate assumes that the deleted vertices have total cost less than r, and it bounds the last recovered value by a product of two ratios of distances. For Theorem 7.5, where the deleted cost may exceed r, Lean instead applies a local estimate along a surviving path in a band of levels. The paper's general conclusion about the span of the retained lines is not stated.
- **Weighted graphs of maximum degree 18 (Corollary C.3).** The bounds on degrees and weights are proved for the outputs of the reduction. A test of whether an arbitrary input satisfies them is not formalized. The paper has one in its proof.
- **Planar bipartite graphs (Theorem 3.7).** A test for the graph class is not formalized.
- **Encoding time (Propositions 4.10 and C.1).** The time needed to encode a general partial specification is not formalized.
- **Hardness of approximation (Theorem 1.3 and Corollary 3.5).** The routine last step from a gap problem to hardness of approximation is not formalized.

Most remarks outside the numbered statements are not formalized either.

A proof checker confirms that the theorems follow from the definitions. Whether the definitions say what the paper means is for a reader to judge. [docs/DEFINITIONS.md](docs/DEFINITIONS.md) is a short reading list for that.

## Build

You need [elan](https://github.com/leanprover/elan) (the Lean toolchain manager), Git, and several gigabytes of free disk space. The Lean version (4.24.0) and all dependencies are pinned.

```
lake exe cache get
lake build
```

The first command downloads compiled Mathlib files. The second checks all proofs of this project. It took about 9 minutes on four cores with 15 GB of memory. Linter warnings are expected, errors are not. On a machine with little memory, add `weakLeanArgs = ["-j1", "-M2048"]` to the `[[lean_lib]]` section of `lakefile.toml`.

Do not run `lake update`. It would replace the pinned versions.

To see the main statements and repeat the axiom audit (Python 3.10 or newer, no packages):

```
lake env lean Results.lean
python3 scripts/audit.py
```

The audit lists every public theorem in `MRCN/`, asks Lean for the axioms each one uses, and fails if any other axiom appears. It took about 4–5 minutes on the same machine and used three Lean processes. Use `--jobs 1` if memory is short.

## Contents

| Path | Contents |
|---|---|
| `MRCN/`, `MRCN.lean` | The proofs: 576 modules, 4,392 public theorems |
| `Results.lean` | The theorems that correspond to the paper |
| `docs/` | Result map, definitions to read, cited inputs |
| `Audit.lean`, `scripts/audit.py` | The axiom audit. `Audit.lean` is generated |
| `scripts/regenerate.py` | Rebuilds the three Lean files with finite tables from the certificate data and compares them |
| `verification/` | Output of the recorded build and audit |

Some modules prove a result by a second route or in an earlier form, for example with declared step counts instead of Turing machines. The theorems in `docs/RESULTS.md` are the ones to cite.

All declarations are in the namespace `MRCN`. The name stands for *maximum rectilinear crossing number*.

## Use of AI

This work made extensive use of GPT, Claude and Gemini models, with the major mathematical advances made by GPT models. Claude and Gemini models contributed further arguments and simplifications, as well as independent proof checks. Much of the Lean formalization was written with Claude and GPT models. The author takes full responsibility for the content of the paper.

## License

[Apache License 2.0](LICENSE), the license that Mathlib uses.

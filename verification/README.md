# Recorded build and audit

December 24, 2026. Linux x86-64, 4 cores, 15 GB of memory. Lean 4.24.0, Mathlib v4.24.0 (commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The other packages have the commits in `lake-manifest.json`. Mathlib was downloaded in compiled form, and every module of this project was compiled from source.

| Command | Result |
|---|---|
| `lake exe cache get` | 7,335 files |
| `lake build` | Successful, 3,669 jobs, about 9 minutes from scratch. The last build reused the modules that had not changed since an earlier one. 22 linter warnings, no errors |
| `lake env lean Results.lean` | Successful, output in [results.txt](results.txt) |
| `python3 scripts/audit.py` | 576 modules, 4,392 public theorems, output in [axioms.txt](axioms.txt), 5 minutes |
| `python3 scripts/regenerate.py` | The three generated files are reproduced exactly |

The audit found no axioms other than `propext`, `Classical.choice` and `Quot.sound`. It also checks that no source file contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `run_tac` or `run_cmd`, and that `MRCN.lean` imports every module.

On December 28, 2026, the numbers and names of the paper's statements were updated in comments of 59 Lean files and in one generator script. Without comments, all Lean files are identical to the ones that were built and audited, so the build and the audit were not repeated. `python3 scripts/regenerate.py` was run again, with the same result.

[SHA256SUMS](SHA256SUMS) has the current hashes of the files, with the updated comments. To compare them, run `shasum -a 256 -c verification/SHA256SUMS` from the root of the repository.

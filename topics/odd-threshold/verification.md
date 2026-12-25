# Verification of odd-order threshold stabilization

**25 December 2026.** Lean 4.37.1 was the latest stable release at the time of the audit.

[Conjecture 4.5.1](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70) quantifies over every positive stage count and positive odd order. Both formal statements require a positive history length that works for every longer history. A separate specification agent wrote the statements without importing the proof modules. Neither specification assumes a bound on the history, attainment or an optimizer.

- [The polynomial specification](lean/KPolynomial.lean) uses [the unscaled Taylor equations](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=35), including consistency, and [all derivatives on the original interval](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=45) $(-r,0]$. [The proof](lean/KTransfer.lean) includes continuity at the left endpoint and both directions of the [Taylor conversion](lean/KBasis.lean). Taking the supremum over common positive radii with zero adjoined implements [Definition 4.2.1](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=62), including tuples with zero polynomials.
- [The LP specification](lean/KQuestion.lean) independently encodes LP 1, including the mass equation. [The order conversion](lean/KOrder.lean) proves the moment formulation. [The LP proof](lean/KSolution.lean) combines separation, degree restoration, a joint tail estimate and strict perturbation. [The final supremum argument](lean/KClose.lean) includes the zero case and padding. Both exports cover the entire claim in their respective formulations.

## Clean build and kernel replay

Use a clean checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access for the dependencies. The [Ubuntu workflow](../../.github/workflows/odd-threshold.yml) also pins the distribution checksum. Run each step from the repository root in the same shell.

1. Install the release. The [build environment](../../shared/lean/release-4.37.1/environment.sh) selects it, checks its revision, checks out mathlib and verifies dependency revisions against its lockfile.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

2. Build into a new directory. The optional cache fetch uses the locked mathlib dependencies. The script checks the imports with Lake and treats project warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/odd-threshold/lean/verify.sh "$out"
```

Expect `PASS Threshold.stabilization` and `PASS Threshold.polynomialStabilization`. [The driver](lean/verify.sh) uses `leanexport` to export both standalone specifications before any proof module. Each specification must be an exact byte prefix of its theorem export. [The auditor](../../shared/lean/release-4.37.1/check.py) checks that the type is the specified proposition itself, that its definition occurs in the export and that the whole export is reachable. The driver checks the axiom lists and runs `leanchecker --from-export`, `nanoda_bin` with the [restricted configuration](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import` on each proof.

3. Compare the SHA-256 records and declaration counts. Expect four silent comparisons with exit status zero.

```sh
t=topics/odd-threshold
cmp "$t/export.json" "$out/summary.json"
cmp "$t/statement.txt" "$out/statement.log"
cmp "$t/polynomial.json" "$out/polynomial-summary.json"
cmp "$t/polynomial-statement.txt" "$out/polynomial-statement.log"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

Local macOS arm64 runs built the project modules with the stable release and cached imports. Each theorem reported exactly `[propext, Classical.choice, Quot.sound]`. Both complete exports passed the default kernel, the independent Rust kernel Nanoda and Lean4Lean. The last column records Lean4Lean’s own count. The Linux job requires matching export digests from the pinned checkout.

| Export and audit | Statement bytes matched | Reachable declarations and Nanoda count | Lean4Lean count |
|---|---:|---:|---:|
| [LP 1](export.json) | [34,909,266](statement.txt) | 17,644 | 16,483 |
| [Stability polynomials](polynomial.json) | [43,161,808](polynomial-statement.txt) | 18,104 | 16,927 |

## Review record

Two fresh agent-assisted reviews checked the anonymous paper against the primary sources. The [blind reviewer](blind-review.md) checked the argument before comparing the formal definitions and proofs. The [second reviewer](reader-review.md) checked the written mathematics independently of Lean. Both found the proof complete. These are project reviews, without a claim of journal peer review.

The manuscript now flags the missing zero index and cites the author’s correction. It shows the falling-factorial identity in Lemma 2, credits the one-stage quadratic multiplier before Lemma 5 and gives the reviewers’ degree-two obstruction after that lemma. Section 5 points to this record and separates the namespace and theorem name to fix a margin overflow. The changes leave all hypotheses and the argument intact.

The five rendered pages were inspected. The clean source build produced the same PDF without unresolved citations or layout errors. The AMS pages returned HTTP 403 to automated checks. We verified the DOI metadata against Crossref and linked the authors’ PDFs under the printed DOIs. All seven final manuscript links responded successfully. The [literature review](literature.md) records search limits.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25634183](https://doi.org/10.5281/zenodo.25634183) contains all fifteen checked Lean files from [commit fd138c0](https://github.com/ProgramComputer/open-math-research/commit/fd138c05587efbecc979ee6e7b7151a47568c5b9). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51807538235) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51808023594) both reproduced the two statement and proof hashes, axiom lists and three kernel verdicts for each export.

The public ZIP has SHA-256 `b5876aa09b40e0ef323f0f822246ddf9587aebc1dcbc4cee7d3904142bd3f86d`. The [independent archive review](archive-review.md) matched all fifteen source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare or copy its fifteen `.lean` files to `topics/odd-threshold/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

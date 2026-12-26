# Verification of the two-stage comparison

**25 December 2026.** The target is [Conjecture 4.5.2, p. 48](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70). The disproof and corrected comparison are Theorem 1 of the [paper](paper.pdf).

## Statement audit

The separate file [GQuestion.lean](lean/GQuestion.lean) states `Threshold.TwoStageComparison`. Its only project import is the [polynomial definition](../odd-threshold/lean/KPolynomial.lean) used for the companion problem. The specification has no dependency on the construction or its supporting lemmas. The [independent reviewer](independent.md) compared the two definitions with the sources.

- `PolyFeasible 2 k p r` takes real stability polynomials of degree at most two, all derivative orders including zero on $(-r,0]$, and all coefficient rows through $p$ including the constant. The [Taylor conversion](../odd-threshold/lean/KTransfer.lean) and [polynomial tests](../odd-threshold/lean/KOrder.lean) connect those original conditions to the proof.
- `Implicit k d r` includes a separate nonnegative current derivative coefficient. It tests all polynomials through degree $d$ in the backward lag coordinate. Reversing time changes the derivative sign and preserves the space of polynomials. See [the source discussion](literature.md).
- The two optima at a fixed history use real suprema with zero adjoined. [GComparison.lean](lean/GComparison.lean) proves bounds at every positive history, simultaneous attainment and equality at every sufficiently large history, and a strictly better lower-order implicit value at a finite history for $n\ge1$. The order variable is $p=2n+1$. Applying the attainment result at $n-1$ gives existence of the preceding implicit maximum. A single history beating the explicit upper bound already excludes the conjectured equality.

The checked theorem includes the whole comparison. Uniqueness, the first common history, strict positivity of the current derivative coefficient, exact order as opposed to order at least the specified value, and the cubic example are paper refinements. No separate formal coverage is claimed for them.

## Proof dependencies

The [interval sign rule](lean/GCross.lean) supplies positivity for the [boundary argument](lean/GBoundary.lean). The [inverse operator](lean/GMoment.lean) makes translations and changes of order explicit. [First contact](lean/GContact.lean), [finite quadrature](lean/GQuadrature.lean) and the [sumset estimate](lean/GSum.lean) combine to [exclude all lower degrees](lean/GJump.lean). The [implicit](lean/GImplicit.lean) and [explicit](lean/GExplicit.lean) arguments then bound arbitrary competing formulas. The implicit upper certificate in Lean uses the factor argument at the end of the paper.

## Clean build and kernel replay

Use a clean checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access for the dependencies. The [Ubuntu workflow](../../.github/workflows/two-stage-threshold.yml) also pins the distribution checksum. Run each step from the repository root in the same shell.

1. Install the release. The [build environment](../../shared/lean/release-4.37.1/environment.sh) selects it, checks its revision, checks out mathlib and verifies dependency revisions against its lockfile.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

2. Build into a new directory. The optional cache fetch uses the locked mathlib dependencies. The script checks the imports with Lake and treats project warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/two-stage-threshold/lean/verify.sh "$out"
```

Expect `PASS Threshold.two_stage_comparison`. [The driver](lean/verify.sh) uses `leanexport` to export the standalone specification before compiling the new proof modules. The specification must be an exact byte prefix of its theorem export. [The auditor](../../shared/lean/release-4.37.1/check.py) checks that the type is the specified proposition itself, that its definition occurs in the export and that the whole export is reachable. The driver checks the axiom lists and runs `leanchecker --from-export`, `nanoda_bin` with the [restricted configuration](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import` on the proof.

3. Compare the SHA-256 records and declaration counts. Expect two silent comparisons with exit status zero.

```sh
t=topics/two-stage-threshold
cmp "$t/export.json" "$out/summary.json"
cmp "$t/statement.txt" "$out/statement.log"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

Local macOS arm64 runs built the project modules with the stable release and cached imports. The final theorem reported exactly `[propext, Classical.choice, Quot.sound]`. The complete export passed the default kernel, the independent Rust kernel Nanoda and Lean4Lean. The last column records Lean4Lean’s own count. The Linux job requires matching export digests from the pinned checkout.

| Export and audit | Statement bytes matched | Reachable declarations and Nanoda count | Lean4Lean count |
|---|---:|---:|---:|
| [Two-stage comparison](export.json) | [43,182,241](statement.txt) | 18,566 | 17,377 |

## Checks on the written argument

The [independent agent-assisted source and argument review](independent.md) checked the original definitions, reconstructed the order-four example, and identified a direct proof of positivity of the implicit derivative. The [blind agent-assisted assessment](blind-review.md) separately addresses the manuscript and the scope of the Lean theorem.

For a separate arithmetic check, use Python 3.10 or later with the standard library and assertions enabled.

```sh
python3 topics/two-stage-threshold/example.py
```

Expect `PASS` for orders two and four. The [script](example.py) tests the signs by discriminants and endpoint values. It checks the five order-four moment identities by reducing the scaled residuals modulo the cubic. The root count, grid signs and upper certificates are justified in Sections 4–6 of the paper. No floating-point approximation is needed.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25646014](https://doi.org/10.5281/zenodo.25646014) contains all 26 checked Lean files from [commit 16c8f7a](https://github.com/ProgramComputer/open-math-research/commit/16c8f7a08b7d539ceb0bf439a08601be47ea59d7). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51888154668) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51888633184) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `279b2da2b5793638f91bc1f103f3fc0bb3a15f1db99edda76e4d92392e5b51b2`. The [independent archive review](archive-review.md) matched all 26 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare its 11 `G*.lean` files with `topics/two-stage-threshold/lean/` and its 15 `K*.lean` files with `topics/odd-threshold/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

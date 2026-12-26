# Verification of the two-stage history bound

**25 December 2026.** The target is the square prediction in the paragraph beginning “Furthermore” in [Ketcheson’s note](https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4). The result is [Theorem 1](paper.pdf#page=1).

## Statement and proof

The separate [specification](lean/SQuestion.lean) imports only the [polynomial model](../odd-threshold/lean/KPolynomial.lean) from this project. It defines the maximizing histories by comparison with every positive integer length. `IsLeast` includes membership. The claimed minimum therefore exists in each case of the quantitative bound. The universal square prediction covers all $m\ge1$.

[Threshold.history_obstruction](lean/SResolution.lean) proves `Threshold.HistoryObstruction`. This is the strict inequality $25m^2<24k_0(2,2m-1)$ for every $m\ge256$, together with the negation of the square prediction. Taking $m=256$ suffices for that negation. The [independent review](independent.md) compares the original definitions and the specification.

1. [Fixed-history attainment](lean/SFixed.lean) uses finite separation and continuity to rule out an unattained positive supremum. At the optimum a [sharp grid](../two-stage-threshold/lean/GJump.lean) forces the weights on both lower stages to vanish. The remaining weights test any polynomial nonnegative on the scaled lags up to the required degree.
2. The [moment identity](lean/SGamma.lean) uses the polynomial inverse of $I-D/r$. The [basis](lean/SLaguerre.lean) and [expansion](lean/SExpansion.lean) give the two [quadratic forms](lean/SForms.lean) without invoking analytic integration.
3. [Slowly varying](lean/SLow.lean) and [alternating](lean/SHigh.lean) coefficients give exact inequalities. The [endpoint bounds](lean/SEndpoints.lean) eliminate the positive radius by multiplication. The theorem ranges over all maximizing histories before specializing to the least one.

The $68{,}688$ bound at order 511, the asymptotic statement and transfer to implicit histories are outside this formal theorem. The uniform bound gives $68{,}267$ at order 511.

## Clean build and kernel replay

Use a clean checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access for the dependencies. The [Ubuntu workflow](../../.github/workflows/two-stage-history.yml) also pins the distribution checksum. Run each step from the repository root in the same shell.

1. Install the release. The [build environment](../../shared/lean/release-4.37.1/environment.sh) selects it, checks its revision, checks out mathlib and verifies dependency revisions against its lockfile.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

2. Build into a new directory. The optional cache fetch uses the locked mathlib dependencies. The script checks the imports with Lake and treats project warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/two-stage-history/lean/verify.sh "$out"
```

Expect `PASS Threshold.history_obstruction : Threshold.HistoryObstruction, Lean, Nanoda and Lean4Lean.`. [The driver](lean/verify.sh) uses `leanexport` to export the standalone specification before compiling the new proof modules. The specification must be an exact byte prefix of its theorem export. [The auditor](../../shared/lean/release-4.37.1/check.py) checks that the type is the specified proposition itself, that its definition occurs in the export and that the whole export is reachable. The driver checks the axiom lists and runs `leanchecker --from-export`, `nanoda_bin` with the [restricted configuration](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import` on the proof.

3. Compare the SHA-256 records and declaration counts. Expect two silent comparisons with exit status zero.

```sh
t=topics/two-stage-history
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
| [History bound](export.json) | [43,165,915](statement.txt) | 18,636 | 17,445 |

## Independent checks

A [separate reviewer](independent.md) checked the model, the implication for all tied histories, the two exact test polynomials and the formal specification. A [fresh blind review](blind-review.md) checked the argument and readability before inspecting the Lean sources.

The [arithmetic reconstruction](independent.py) needs Python 3.8 or later with assertions enabled and uses only the standard library. From the repository root run

```sh
python3 topics/two-stage-history/independent.py
```

Expect exact finite differences, a lower bound of 68,688 at $m=256$, and a final `PASS`. The program checks the Laguerre sums against monomial moments, then uses polynomial degree bounds and finite differences for the two inequalities. It does not test global optimality by numerical search.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25646621](https://doi.org/10.5281/zenodo.25646621) contains all 36 checked Lean files from [commit 3bbba2f](https://github.com/ProgramComputer/open-math-research/commit/3bbba2fea1b2706c318b3cb1ec526ab3b1cd0a01). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51893703406) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51894014017) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `dfdfea6a79b66098b0e151957e36c8f2fe09724b2b39e043cb7f89ec56c2a15b`. The [independent archive review](archive-review.md) matched all 36 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare its 10 `S*.lean` files with `topics/two-stage-history/lean/`, its 11 `G*.lean` files with `topics/two-stage-threshold/lean/` and its 15 `K*.lean` files with `topics/odd-threshold/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

# Verification of the gradient-norm disproof

## What Lean checks

[`Stationarity.resolution`](lean/NResolution.lean) proves [`Stationarity.Disproof`](lean/NTarget.lean), the negation of the gradient-norm part of [Anonymous, §15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). An independent reviewer wrote [the question](lean/NQuestion.lean) from [§2, Table 2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) using the existing [Euclidean coordinates](../lean/GBase.lean) and [function and trajectory definitions](../lean/GQuestion.lean). The statement quantifies over positive lengths, $L,R>0$ and positive schedules. The score takes a supremum of squared gradient norms at the weighted point in all finite positive dimensions, divided by $L^2R^2$. The infimum over fixed simplex weights is outside this supremum.

The [directed review](review/README.md) justifies squaring before the supremum. It also explains the characterization of smooth convex functions in the formal statement. Global support at each point implies convexity. Applying support in both directions bounds the first-order remainder between zero and $L\Vert y-x\Vert^2$, so the supporting field is the derivative. Differentiable convex functions satisfy the tangent inequality. Lean uses this first-order characterization directly.

1. [Finite data](lean/NData.lean) and the [shared interpolation](../lean/GInterpolation.lean) and [extension](../lean/GExtend.lean) results connect actual runs with finite constraints in [both directions](lean/NGlobal.lean). [Realization](lean/NScale.lean) enforces the updates and the output site on a global function, with a minimizer and a radius bound.
2. The [lower example](lean/NLower.lean) and [universal bound](lean/NUpper.lean) are proved from explicit data in Lean. The upper proof uses a sum of squares coordinate by coordinate. Neither proof trusts the Python checks. The bound controls [gradient variation](lean/NHigh.lean) above the benchmark.
3. [Geometry](lean/NGeometry.lean), [translation](lean/NShift.lean) and [repair of the inequalities](lean/NRepair.lean) give a [uniform improvement factor for the adversary](lean/NNear.lean) for weights near the endpoint. A [scalar example](lean/NFar.lean) handles the other weights.
4. In the [final file](lean/NResolution.lean), `endpoint_bounds` gives strict benchmark excess and an upper bound. `strict` and `optimal` prove that the last iterate uniquely minimizes the score. `resolution` contradicts the proposed equivalence at $L=R=1$ and three specified steps. The argument uses suprema and does not assume the existence of an extremizer.

The verification claim concerns this dimension-free disproof. The auxiliary inequality `narrow` compiles in the same file but is not needed in the replay of `resolution`. The scaling observation for arbitrary $L,R$, the fixed-dimension conclusion and the [longer schedules](paper.pdf#page=8) are paper results.

## Clean build and kernel replay

Start in a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../../.github/workflows/gradient-averaging-norm.yml) checks the stable release download against a pinned digest.

1. At the repository root choose an unused output path. Run the [verification driver](lean/verify.sh). It copies six shared modules from [the parent folder](../lean) and 15 modules from [this folder](lean), then loads [the pinned environment](../../../shared/lean/release-4.37.1/environment.sh).

~~~sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/gradient-averaging/norm/lean/verify.sh "$out"
~~~

Expect `PASS Stationarity.resolution : Stationarity.Disproof, Lean, Nanoda and Lean4Lean.` The driver builds the four specification modules and exports the statement before compiling the other 17 modules. It treats warnings as errors, compares the exact export prefix and checks the theorem type, axiom list and reachable declarations with the [export auditor](../../../shared/lean/release-4.37.1/check.py). It runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

~~~sh
cmp topics/gradient-averaging/norm/statement.txt "$out/statement.log"
cmp topics/gradient-averaging/norm/export.json "$out/summary.json"
~~~

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 26 December 2026 the stable release endpoint returned `v4.37.1`. The local macOS arm64 run used cached dependencies at the revisions above and a fresh compilation directory. The [separate specification](statement.txt) matched the first 34,243,094 bytes of the solution export. The [audit](export.json) checked the exact type, found every one of the 11,204 declarations reachable and reported only `propext`, `Classical.choice` and `Quot.sound`. Lean's default kernel accepted the solution. Nanoda checked 11,204 declarations with no errors. Lean4Lean reported 10,318 checked declarations.

## Independent checks

The [directed reviewer](review/README.md) checked the two preliminary drafts identified by hash there, reconstructed the exact data independently and wrote the specification. The manuscript uses the dimension-preserving argument of the second draft. The [fresh blind reviewer](blind-review.md) read the anonymized paper and checked the arithmetic, proof and exposition before inspecting the Lean sources. Both reviews were agent-assisted. The revised text explains that $v_i$ are the negatives of the affine intercepts.

On 26 December 2026 the [two arithmetic checks](README.md#reproduce-the-calculations) passed. There are 20 ordered comparisons between distinct sites, 12 strict, and five positive leading principal minors. The independent output matched the [stored transcript](review/independent.txt). The clean Tectonic build, reference checks and link checks used `python3 -B shared/manuscripts/check.py --build --links topics/gradient-averaging/norm/paper.tex`. All ten pages were inspected, including the matrices on page 5.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25660411](https://doi.org/10.5281/zenodo.25660411) contains all 21 checked Lean files from [commit 143eee2](https://github.com/ProgramComputer/open-math-research/commit/143eee23b37d6d41065fdfd8668ed481846df9d8). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51966069187) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51966424057) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `aaccab793ec8579eec0a62ca74615d0fb62ca33efce128719af4afea9a5452f8`. The [independent archive review](archive-review.md) matched all 21 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 15 N-prefixed files with the sources in `topics/gradient-averaging/norm/lean/` and the six G-prefixed files with their namesakes in `topics/gradient-averaging/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

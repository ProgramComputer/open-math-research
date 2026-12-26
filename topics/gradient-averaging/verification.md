# Verification of the objective-gap disproof

## Claim and scope

[`Average.resolution`](lean/GResolution.lean) proves [`Average.Disproof`](lean/GTarget.lean), the negation of the objective-gap equivalence in [Anonymous, §15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The [independent statement](lean/GQuestion.lean) uses [finite Euclidean coordinates](lean/GBase.lean). The directed reviewer wrote the statement from [§2, p. 4](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=4) before seeing the proof. It quantifies over positive lengths, positive $L,R$ and positive steps. One fixed weight vector is chosen outside the supremum over dimensions, functions, minimizers and starts. The normalized gaps include the factor $2/(LR^2)$.

`SmoothConvex` uses a supporting slope at every point and a Lipschitz bound in squared Euclidean distance. These are equivalent to convexity and differentiability with Lipschitz gradient. Applying support at a convex combination and summing gives convexity. The two support bounds and Cauchy–Schwarz place the remainder between zero and $L\Vert y-x\Vert^2$. This identifies the gradient. Conversely, convexity gives the tangent bound by a directional derivative. This explanation identifies the source convention. Lean works directly with global support and the Lipschitz condition.

- [Model](lean/GModel.lean) and [interpolation](lean/GInterpolation.lean) derive the necessary ordered inequalities. [Extension](lean/GExtend.lean) realizes compatible data by a function on the entire space, proving attainment by completeness. The coordinate and necessary interpolation arguments adapt the repository's [linear composition proof](../linear-composition/README.md).
- [Lower witness](lean/GLower.lean) checks the three-dimensional radius, updates and ordered comparisons over integers, transfers the inequalities to the reals and invokes the extension theorem. [Direction 0](lean/GDir0.lean), [direction 1](lean/GDir1.lean) and [direction 2](lean/GDir2.lean) prove universal bounds using explicit weighted squares and interpolation slacks. The Python calculations are separate from the Lean proof.
- [Finiteness](lean/GBounds.lean) and [the supporting inequality](lean/GMargins.lean) give the ingredients for [`Average.separation` and `Average.endpoint_optimal`](lean/GResolution.lean). The supremum comparison uses a feasible lower example and covers arbitrarily small positive masses on earlier points. `Average.exceeds` proves the strict benchmark inequality. Together these disprove the unrestricted gap claim.

The fixed-dimension observation and open-set extension in the [paper](paper.pdf#page=6) are outside this Lean claim. The proof makes no assertion about the gradient norm.

## Clean build and kernel replay

Use a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../.github/workflows/gradient-averaging.yml) also checks the stable release download against a pinned digest.

1. Start at the repository root. Choose a new output path and run the [verification driver](lean/verify.sh). It uses the [shared release environment](../../shared/lean/release-4.37.1/environment.sh) and treats warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/gradient-averaging/lean/verify.sh "$out"
```

Expect `PASS Average.resolution : Average.Disproof, Lean, Nanoda and Lean4Lean.` The driver compiles the three specification modules and exports the statement before compiling the other 13 modules. It compares the exact prefix, checks the type, axioms and reachable declarations with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

```sh
cmp topics/gradient-averaging/statement.txt "$out/statement.log"
cmp topics/gradient-averaging/export.json "$out/summary.json"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The local macOS arm64 build used cached dependencies at these pins. The [independent specification](statement.txt) matched the first 34,243,454 bytes of the joint export. The [solution audit](export.json) confirmed the exact type, all 10,958 declarations reachable, and only `propext`, `Classical.choice` and `Quot.sound`. Lean's default kernel accepted the solution. The independent Rust kernel Nanoda checked 10,958 declarations with no errors. Lean4Lean reported 10,084 checked declarations. The replay used a fresh build directory with source files only before compilation.

## Independent review

A [directed reviewer](review/review.md) reconstructed the three-dimensional example and all the matrices using [determinants](review/check.py). A [fresh blind reviewer](blind-review.md) checked the source question, anonymized manuscript and arithmetic before examining the Lean proof, including its directional identities. Both reviews were agent-assisted. The manuscript now names the worst-case gap in the title, gives the Huber trajectory explicitly, and states the Python prerequisite and expected counts.

On 26 December 2026 the two Python checks from the [topic README](README.md) reproduced all 20 strict off-diagonal comparisons, 15 positive pivots and 15 positive leading minors. The minimum slack was $355679509/2200000000000000$. The normalized penalty per unit of earlier weight is $80/20093741$. A clean Tectonic build and URL checks used `python3 -B shared/manuscripts/check.py --build --links topics/gradient-averaging/paper.tex`. All seven pages were inspected.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25659842](https://doi.org/10.5281/zenodo.25659842) contains all 16 checked Lean files from [commit d013e68](https://github.com/ProgramComputer/open-math-research/commit/d013e68095ee8cce71697b39b3baa8bef1141c58). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51963397759) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51963751810) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `115aad66156b1cda906032c3b48cc4dd519cad76374269db4cc0d8cbe4c7c0be`. The [independent archive review](archive-review.md) matched all 16 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 16 Lean files with the sources in `topics/gradient-averaging/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

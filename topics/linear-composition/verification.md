# Verification of the one-step separation

**25 December 2026.** Lean 4.37.1 was the latest stable release at this audit. The [journal conjectures](https://research.dial.uclouvain.be/server/api/core/bitstreams/61e5c6e9-4fcc-4a40-9b61-7f1392ec693a/content#page=14) assert two equalities of worst errors and a specific formula. One strict separation suffices. It requires a bound uniform in the dimension, the function and the scalar. Merely beating the formula would leave Conjecture 4.1 open.

A separate specification agent wrote [`Composition.Counterexample`](lean/LQuestion.lean) without importing proof modules. The final theorem [`Composition.separation`](lean/LSolution.lean) has exactly this type. It takes $N=1$, $\mu=11/27$, $m=0$, $h=25/18$ and the normalization of §4.1. The formal statement uses existence of one such instance to refute universal claims. The proof term supplies these parameters.

- Coordinates are real functions on a finite index set. `Model` uses the lower quadratic support and squared Euclidean gradient Lipschitz inequality. Every admissible scalar example satisfies these. [The upper model and remainder](lean/LModel.lean) follow from these two conditions, by bisection. The proof checks a uniform differentiability estimate for the witness.
- [The operator and function](lean/LWitness.lean) satisfy the conditions globally, including linearity, the adjoint identity, contraction, both symmetric quadratic form bounds and optimality at the stated minimizer. The update uses the original $M^{\mathsf T}G(Mx)$. One square matrix is allowed in both classes.
- [The scalar proof](lean/LScaling.lean) covers every real $\alpha$ with $\alpha^2\le1$, including zero. It uses [interpolation](lean/LInterpolation.lean), [two squares](lean/LSquares.lean) and [a choice of curvature](lean/LParameters.lean). [The final proof](lean/LSolution.lean) checks the root, uniqueness on the source interval, nonzero denominators and strict excess over the scalar bound and (4.8). Squaring the clamped nonnegative scale replaces the projection endpoints by their squares.
- The paper also illustrates attainment and nesting of operator classes for positive lower spectral bounds. These observations are outside the formal theorem. The theorem does not compute either unrestricted supremum.

## Clean build and kernel replay

Use a clean checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access for the dependencies. The [Ubuntu workflow](../../.github/workflows/linear-composition.yml) also pins the distribution checksum. Run each step from the repository root in the same shell.

1. Install the release. The [build environment](../../shared/lean/release-4.37.1/environment.sh) selects it, checks its revision, checks out mathlib and verifies dependency revisions against its lockfile.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

2. Build into a new directory. The optional cache fetch uses the locked mathlib dependencies. The script checks the imports with Lake and treats project warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/linear-composition/lean/verify.sh "$out"
```

Expect `PASS Composition.separation`. [The driver](lean/verify.sh) uses `leanexport` to export the standalone specification before any proof module. The specification must be an exact byte prefix of its theorem export. [The auditor](../../shared/lean/release-4.37.1/check.py) checks that the type is the specified proposition itself, that its definition occurs in the export and that the whole export is reachable. The driver checks the axiom lists and runs `leanchecker --from-export`, `nanoda_bin` with the [restricted configuration](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import` on the proof.

3. Compare the SHA-256 records and declaration counts. Expect two silent comparisons with exit status zero.

```sh
t=topics/linear-composition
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
| [One-step separation](export.json) | [30,734,379](statement.txt) | 10,367 | 9,533 |

## Arithmetic and independent review

Run the [two Python checks](README.md) with assertions enabled. The first recalculates the rational values and verifies the polynomial identities. In the two-square identity (4) multiply by $tD(1+A)^2$ and replace $t\kappa$ by $1-A$. The resulting one-coordinate polynomial has degree at most $4,5,2,2,2$ in $t,A,x,p,q$ respectively, from $D=A^2+t(1+A)$ and $y=x-tp$. Evaluating on the product of grids with one more point than each degree proves the identity by successive univariate interpolation. Summing gives the vector identity. The cubic factorization needs four evaluations. The independent arithmetic check uses a different scalar certificate. Both checks passed.

The [independent mathematical review](independent.md) reconstructed the example and bounded every scalar run. The [fresh blind review](blind-review.md) assessed the anonymous argument and exposition before comparing the Lean coverage with the source. Both reviews were agent-assisted.

The blind reviewer caught an incorrect normalization in the separate scalar attainment example. The corrected manuscript states $F(s)=\alpha^2 f(s)$ and derives the step using $h\alpha^2$. Its arithmetic and the separation proof were unchanged. We also explained the near tie between the scalar branches and how setting the second coefficient to zero determines the reduced curvature. The exported proposition requires a strict excess. The paper and both exact arithmetic checks supply its size.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25644134](https://doi.org/10.5281/zenodo.25644134) contains all nine checked Lean files from [commit aa13286](https://github.com/ProgramComputer/open-math-research/commit/aa1328694487a944e34d3c5b14cc292b981dfb55). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51873681078) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51873915795) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `4ff5113d93ecd4d191b7c7a0d57a123c7d139ff4a20c8c04e44870238d926010`. The [independent archive review](archive-review.md) matched all nine source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare or copy its nine `.lean` files to `topics/linear-composition/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

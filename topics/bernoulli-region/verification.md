# Verification of the two-Bernoulli convexity theorem

[Tilt.resolution](lean/Resolution.lean) proves [Tilt.Claim](lean/TiltClaim.lean). The source is [Schlemm, Problem 1, p. 3](https://arxiv.org/pdf/1405.4496v1#page=3). The theorem checks the chord property including the derivative criterion of Theorem 1.2(iii).

## Scope and definitions

For interior parameters below the antidiagonal the statement uses the derivative of the normalized logarithm of the product in the source. Its derivative is required only at positive arguments strictly before the mode. The value at zero in the Lean definition is immaterial. Above the antidiagonal both parameters are complemented as on p. 11. On the antidiagonal the definition uses Lemma 3.1 on p. 4. Both equal deterministic pairs are included. Intermediate points of every nonconstant open chord are in the open square, satisfy the region predicate and obey the strict antidiagonal bound. This also proves convexity if either or both deterministic corners are removed. The [paper](paper.pdf) gives an additional argument about the topological closure. That strengthening lies outside the Lean statement.

## Proof modules

- [Definitions](lean/Definitions.lean), [Hyper](lean/Hyper.lean) and [Ratio](lean/Ratio.lean) give the elementary hyperbolic estimates and the secant inequality.
- [Shape](lean/Shape.lean) and [BasicTilt](lean/BasicTilt.lean) define the height tests. [SignAlgebra](lean/SignAlgebra.lean) and [Sign](lean/Sign.lean) prove their equivalence with the original interval test, including the intermediate value argument in Lemma 3.
- [Cap](lean/Cap.lean) and [Ramp](lean/Ramp.lean) treat the straight part of the upper bound. The proof at zero uses two derivative inequalities in place of a Taylor expansion.
- [TiltInverse](lean/TiltInverse.lean), [Bend](lean/Bend.lean) and [Slice](lean/Slice.lean) construct the fixed-ratio curves and compare slopes.
- [Support](lean/Support.lean) obtains a supporting line for each test. [Endpoints](lean/Endpoints.lean) proves the strict cap and open-square assertions. [Resolution](lean/Resolution.lean) combines the statements.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/bernoulli-region.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/bernoulli-region"
USE_MATHLIB_CACHE=1 bash topics/bernoulli-region/lean/verify.sh "$out"
cmp topics/bernoulli-region/statement.txt "$out/statement.log"
cmp topics/bernoulli-region/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Tilt.resolution : Tilt.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52453515571) at [65b0645a](https://github.com/ProgramComputer/open-math-research/commit/65b0645a8ccfdca0f1c6bbb6a122dd2f6effe900) built all 16 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 72,001,689 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 31,322 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Tilt.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 31,322 declarations with no errors. Lean4Lean accepted the same export and reported 29,766 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52454422028) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52454940412) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 3a528126](https://github.com/ProgramComputer/open-math-research/commit/3a528126342c5bfa997fec78b2f3c4b1ba425c01).

[Zenodo DOI 10.5281/zenodo.25740178](https://doi.org/10.5281/zenodo.25740178) archives the 16 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `b3b24a78fe2a893c0cfb97651c9c80407ba1eebf13dc7a2fa98194558ac7879a`. Use the pinned tools and commands above at that commit to rebuild the proof.

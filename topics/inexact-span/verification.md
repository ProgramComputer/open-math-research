# Verification of the sharp span lower bound

## Statement comparison

The [specification](lean/InexactClaim.lean) defines a subgradient by its supporting affine inequality, the inexact model for every subgradient and the submodule spanned by the previous oracle replies. It quantifies over the starting point before choosing a function and oracle, and over trajectories afterward. The proof handles $d\ge N+1$, which includes $d\ge N+2$ in [Conjecture 4.4](https://arxiv.org/html/2606.01505v2#S4.Thmthm4). It also checks the zero-tolerance case at exponent zero.

[Inexact.resolution](lean/Resolution.lean) has type [Inexact.Claim](lean/InexactClaim.lean). Its factor tends to one and is chosen independently of the exponent, horizon and all other data. The coefficient in the claim is exactly the one in the source multiplied by this factor, so the difference is $o(1)$ for every fixed exponent. The proof uses [the explicit factor](lean/Benchmark.lean) and constructs a minimizer at distance $D$. The exported proposition itself requires convergence and distance at most $D$.

1. [Scalar profiles](lean/Profiles.lean) give separation, the global bound on penalties and the terminal payoff.
2. [The simplex maximum](lean/OracleBasic.lean) has supporting affine functions. [The model inequality](lean/OracleSmooth.lean) covers every subgradient, including ties.
3. [The minimizer](lean/Minimize.lean) gives the distance bound. [The selection](lean/Support.lean) chooses a maximizing vector with no mass past the next coordinate. The formal argument moves one weight at a time and uses maximality of the receiving weight.
4. [Span induction](lean/Span.lean) gives the last-coordinate lower bound. The source paper's upper guarantee is separate from this theorem.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/inexact-span.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/inexact-span"
USE_MATHLIB_CACHE=1 bash topics/inexact-span/lean/verify.sh "$out"
cmp topics/inexact-span/statement.txt "$out/statement.log"
cmp topics/inexact-span/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Inexact.resolution : Inexact.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52439060671) at [1cc89ba2](https://github.com/ProgramComputer/open-math-research/commit/1cc89ba2353db4cf2b1d4bea299ff3035a995f7a) built all 11 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 86,777,507 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 20,293 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Inexact.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 20,293 declarations with no errors. Lean4Lean accepted the same export and reported 18,971 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52439827866) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52440194923) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 18700f60](https://github.com/ProgramComputer/open-math-research/commit/18700f6089217af9cae72befc0c984d60e3bca8b).

[Zenodo DOI 10.5281/zenodo.25737338](https://doi.org/10.5281/zenodo.25737338) archives the 11 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `1f4512ae09144188fa59d75ee3dbd547cff68056b25a1b3a31dc24bf9a6ea08e`. Use the pinned tools and commands above at that commit to rebuild the proof.

# Verification of the optimal regular schedule

**🟩 Full · Lean 4.37.1** for the deterministic schedule in [Theorem 1(1)](paper.pdf#page=2) and [issue #994](https://github.com/ProgramComputer/open-math-research/issues/994). The [theorem](lean/Resolution.lean) is `AverageControl.resolution : AverageControl.Claim`. Its [independent specification](lean/AverageClaim.lean) imports [the two stochastic matrices, reward vectors, law recursion and block condition](lean/IndependentRegular.lean). The action chooses a rule without access to the realized state. The state variable $p$ is the initial probability of state one.

For each input with strictly contracting law updates, one word $w$, one density $\theta$ and one gain $g$ work simultaneously. The word uses the zero-phase floor formula and has discrepancy strictly below one on every block. Write $S_n(p,v)$ for the cumulative expected reward under a word $v$. For every $\varepsilon>0$ one finite $B$ works for all $p\in[0,1]$, horizons $n$ and competitors $v$.

$$
n(g-\varepsilon)-B \le S_n(p,w), \qquad S_n(p,v) \le n(g+\varepsilon)+B.
$$

Lean also proves that the expected averages of $w$ converge to $g$, that their limit inferior equals $g$ and that each competing limit inferior is at most $g$. The limit inferior is the real supremum of the eventual lower bounds. [BoundedMeans](lean/BoundedMeans.lean) supplies a common lower bound from the original rewards. [Resolution](lean/Resolution.lean) proves the required nonemptiness and upper bounds before using the supremum.

The [first build](https://github.com/ProgramComputer/open-math-research/actions/runs/52777787506) checked the finite estimates, now [an intermediate theorem](lean/UniformOptimum.lean). The 27-module release checks the limit argument as well. See the [statement comparison](comparison.md), [finite-window proof guide](proof.md), [independent audit of the build evidence](ci-review.md) and [manuscript review](reader-review.md).

The stationary threshold construction in Theorem 1(2) and the passage to expectations over randomized policies have written proofs only. The model uses expectations under the distribution recursion. It makes no claim about a selector that can see the underlying state.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/regular-mixing.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/regular-mixing"
USE_MATHLIB_CACHE=1 bash topics/regular-mixing/lean/verify.sh "$out"
cmp topics/regular-mixing/statement.txt "$out/statement.log"
cmp topics/regular-mixing/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS AverageControl.resolution : AverageControl.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 30 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52779320382) at [3fb091ff](https://github.com/ProgramComputer/open-math-research/commit/3fb091ff47ea44fb21035c0b8a3f59192d1302a7) built all 27 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 33,378,185 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 11,231 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Mixing.regularOptimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'IndependentRegular.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'AverageControl.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 11,231 declarations with no errors. Lean4Lean accepted the same export and reported 10,323 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52781437295) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52781888905) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit d9513b53](https://github.com/ProgramComputer/open-math-research/commit/d9513b535596f8eaee048b460b31db2f29795144).

[Zenodo DOI 10.5281/zenodo.25798331](https://doi.org/10.5281/zenodo.25798331) archives the 27 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `f3c45a17cce1565a9006e22fc7e4ba01f800c0810e3a5694b4d1a658ba2f5ebb`. Use the pinned tools and commands above at that commit to rebuild the proof.

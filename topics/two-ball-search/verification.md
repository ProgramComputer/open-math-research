# Verification of optimal hiding with two balls

[SearchClaim.lean](lean/SearchClaim.lean) specifies the [two-ball restriction](https://arxiv.org/pdf/1710.05332v1#page=12) including [four boxes](https://arxiv.org/pdf/2608.05406v2#page=10). [Resolution.lean](lean/Resolution.lean) proves `PairSearch.resolution : PairSearch.Claim` for every finite nonempty set of indices with positive real costs in nonincreasing order. Sorting and tie breaking label the boxes.

* A symmetric table assigns one probability per unordered pair. Adding the diagonal once to the full double sum and halving counts each placement exactly once.
* An efficient deterministic search is an order before the first success and an order for each possible first success. That success identifies all previous misses. The second order skips these empty boxes. The cost charges two hits and the union of the two sets of misses. A repeat inspection of the successful box is possible. See [§7](paper.pdf#page=7) for the equivalence with the observation rules and reduction from randomized play.
* The theorem gives a normalized product law on pairs meeting some prefix and a number $v$. Every search against this law costs at least $v$ in expectation. Every prior has a search costing at most $v$ in expectation. These two quantified inequalities prove optimality.

[Equalizer](lean/Equalizer.lean) and [Block](lean/Block.lean) handle weighted totals. [Filling](lean/Filling.lean) selects the new level. [Delay](lean/Delay.lean), [Draw](lean/Draw.lean) and [Spin](lean/Spin.lean) control the finite averaging used for the reply. [Induction](lean/Induction.lean) proves the required properties for every finite set. The formal statement concerns the optimal Hider law. The explicit randomized Searcher, the characterization of all maximizing prefixes, the operation count and the extra-ball identity for general ball counts are additional written results.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/two-ball-search.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/two-ball-search"
USE_MATHLIB_CACHE=1 bash topics/two-ball-search/lean/verify.sh "$out"
cmp topics/two-ball-search/statement.txt "$out/statement.log"
cmp topics/two-ball-search/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS PairSearch.resolution : PairSearch.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52490331151) at [2ca3e02a](https://github.com/ProgramComputer/open-math-research/commit/2ca3e02afff2d63ce90bc3b9db266c95da34e100) built all 18 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 28,245,409 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 11,021 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'PairSearch.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 11,021 declarations with no errors. Lean4Lean accepted the same export and reported 10,174 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52491188854) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52491571707) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 29150459](https://github.com/ProgramComputer/open-math-research/commit/29150459630589cecd2560e4bffe5a5c8fdf27fc).

[Zenodo DOI 10.5281/zenodo.25748188](https://doi.org/10.5281/zenodo.25748188) archives the 18 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `042a4b0812530e4abf77f70c07dcf97b970774232a93ef1831680d0a9702be12`. Use the pinned tools and commands above at that commit to rebuild the proof.

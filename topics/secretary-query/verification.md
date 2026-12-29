# Verification of the one-query secretary bound

The source [defines the model on pp. 5–7](https://arxiv.org/pdf/2609.19016v1#page=5) and states [the conjectured equality on p. 12](https://arxiv.org/pdf/2609.19016v1#page=12). [Theorem 1](paper.pdf#page=2) supplies an immediate-query rule with a strict improvement for every size. No upper bound on the optimal ratio is required to disprove equality.

## Formal scope

[QueryClaim](lean/QueryClaim.lean) defines a class of legal ordinal lotteries and the event of success. A fixed injective key on natural ranks induces the preliminary order. Every permutation of the first $n$ ranks extends to such a key by fixing all later ranks. The key never enters the rule as an input.

* [Sampling](lean/Sampling.lean) proves normalization and the exact mass of each subset. This is a binomial size followed by uniform sampling. [Drawing](lean/Drawing.lean) partitions the expectation at the best sampled rank, keeping the empty sample as a separate term.
* The only inputs to the lottery are the size, the count above the sample maximum and an observed bit at the first high arrival. The rank predicate for this bit asks whether a lower candidate arrived earlier and every rank from just below the best sample through that candidate was unsampled. This describes the interval between the top two sampled weights. The predicate `beaten` uses only earlier comparisons at the chosen slot. The count identifies the last high arrival.
* [Policy](lean/Policy.lean) checks the two lotteries. [Six](lean/Six.lean) and [Eight](lean/Eight.lean) prove their conditional bounds and combine them for the same order. [Baseline](lean/Baseline.lean) and [Guarantee](lean/Guarantee.lean) handle all remaining counts and sizes. [Resolution](lean/Resolution.lean) proves the strict exponential comparison and exports the theorem.

These are direct definitions of the observable events. The [independent review](blind-review.md) checks the correspondence with the source, including when each observation becomes available. The code does not compute the optimal probability.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/secretary-query.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/secretary-query"
USE_MATHLIB_CACHE=1 bash topics/secretary-query/lean/verify.sh "$out"
cmp topics/secretary-query/statement.txt "$out/statement.log"
cmp topics/secretary-query/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Query.resolution : Query.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52479624359) at [4b69fbed](https://github.com/ProgramComputer/open-math-research/commit/4b69fbed496af3dccc17925aa1bf6dfb421dd340) built all 9 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 52,336,612 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 14,622 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Query.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 14,622 declarations with no errors. Lean4Lean accepted the same export and reported 13,515 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52480257213) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52480610882) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 3bd6ab54](https://github.com/ProgramComputer/open-math-research/commit/3bd6ab547c633d348def803b45916c7bda763c7e).

[Zenodo DOI 10.5281/zenodo.25746061](https://doi.org/10.5281/zenodo.25746061) archives the 9 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `e9d3dfb16be5a0a900b31aba39613ef522c01fbba1b275a5cee4564ed9aa4fbc`. Use the pinned tools and commands above at that commit to rebuild the proof.

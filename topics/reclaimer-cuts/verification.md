# Verification of the reclaimer counterexample

[Proposition 2](paper.pdf#page=2) covers the positive indices preceding Example 2 in [Conjecture 1, printed p. 15](https://ndownloader.figshare.com/files/54422627#page=16). [§2](paper.pdf#page=3) gives the instance. The formal theorem proves the separation even if only one prefix must be nonempty. The inclusive upper bound, sharpness family and quadratic algorithm in Theorem 1 are on paper.

## Two different feasibility tests

* [YardClaim](lean/YardClaim.lean) fixes the two pads, the three intervals and times measured in twentieths. [Routes](lean/Routes.lean) checks a witness of 419 ticks. Each tagged service is a full traversal. Each job is served exactly once. The interpolated positions are compared at every real time from zero through the common finish, including waits. Empty travel in the witness has speed one per tick.
* [Lower](lean/Lower.lean) considers even a left machine alone on a round trip from zero. Assigned jobs form prefixes of the two pads. Repeated tags are allowed. Untagged legs may use any speed up to the limit, so additional traversals can keep their timings. There is no upper bound on the number of turns and waits in the finite list. One long service forces at least 567 ticks, without using any restriction from the right machine.
* [Resolution](lean/Resolution.lean) combines these claims. Both machines serve jobs in the witness. The same strict separation holds if both must work. Since $3\cdot567>4\cdot419$, taking infima preserves the violation. The theorem states the uniform bounds directly. It does not evaluate either optimum.

The [initial review](first-review.md) found a route description that needed correction in the inclusive argument. The [independent blind review](blind-review.md) checked the corrected manuscript and compared the strengthened formal scope. Both reviews were agent-assisted. The clean audit below uses the stronger statement permitting repeated passes.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/reclaimer-cuts.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/reclaimer-cuts"
USE_MATHLIB_CACHE=1 bash topics/reclaimer-cuts/lean/verify.sh "$out"
cmp topics/reclaimer-cuts/statement.txt "$out/statement.log"
cmp topics/reclaimer-cuts/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Yard.resolution : Yard.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52477852463) at [4492fa31](https://github.com/ProgramComputer/open-math-research/commit/4492fa317eb720b49d6db29ac06afe1744d1a11a) built all 4 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 29,822,891 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 8,195 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Yard.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 8,195 declarations with no errors. Lean4Lean accepted the same export and reported 7,464 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52478251650) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52478602912) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit a97defb9](https://github.com/ProgramComputer/open-math-research/commit/a97defb9949ed32e9e1131f74f7fc0439bfb55c4).

[Zenodo DOI 10.5281/zenodo.25745658](https://doi.org/10.5281/zenodo.25745658) archives the 4 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `9db45f75641b62ba2935136fdc6d95e6bef4416cb4ecfa3f86c56839d27d6083`. Use the pinned tools and commands above at that commit to rebuild the proof.

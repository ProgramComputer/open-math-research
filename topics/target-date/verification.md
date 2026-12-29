# Verification of the obstruction to a uniform competitive improvement

The [primary question](https://cris.maastrichtuniversity.nl/ws/files/941728/guid-b02dd819-f08f-434d-ac90-6073e7ab017f-ASSET1.0.pdf#page=8) follows Theorem 3 in §2.1. The comparison is with the factor two of PackTogetherOrDelay. [TargetClaim.lean](lean/TargetClaim.lean) specifies the negation of a strictly better constant valid across all common windows. [Resolution.lean](lean/Resolution.lean) proves it on the subclass of inputs with strictly increasing releases. This suffices even when the adversary may also release requests simultaneously.

* `Input` checks integer times and sizes in $(0,1]$. Both assignments read that exact list. `Window` includes the deadline and excludes the release date. `Assign` fixes each date irrevocably. With the PFD flag set, the choice must be the earliest feasible used date at no extra cost, or the deadline if no such option exists.
* `Feasible` asks for unit bins whose concatenated contents are a permutation of the whole daily list. `Optimal` minimizes this count. `Cost` sums the minima on exactly the nonempty dates. [Downstream](lean/Downstream.lean) proves the criteria for one bin from these definitions. All constructed dates in both assignments need at most one bin. A failed fit with total size above one remains impossible after any rearrangement.
* [Windows](lean/Windows.lean) proves the three PFD choices. [Triples](lean/Triples.lean) checks both sets of dates and the increase of two online. [Offline](lean/Offline.lean) checks the comparison cost, including the small item carried from a preceding group. [Chain](lean/Chain.lean) iterates with decreasing offsets. The formal witness for $n$ groups has $\delta=2n+1$.
* The comparison cost is an upper bound on the optimum. For each nonnegative $c<2$, the witness has online cost strictly greater than $c$ times even that feasible cost. This disproves the uniform improvement. The Lean claim needs neither the exact offline optimum nor a proof of the earlier factor for the other algorithm.

The [paper](paper.pdf#page=2) proves further results. The construction with tied releases, optimality of the comparison packing by volume, the uniform upper bound and the strict fixed-window improvement have written proofs only. The catalog entry is confined to the checked uniform disproof.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/target-date.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/target-date"
USE_MATHLIB_CACHE=1 bash topics/target-date/lean/verify.sh "$out"
cmp topics/target-date/statement.txt "$out/statement.log"
cmp topics/target-date/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS TargetDate.resolution : TargetDate.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52499280966) at [9926a796](https://github.com/ProgramComputer/open-math-research/commit/9926a796cca555098056f9c1fdc8fa24101ac7f0) built all 7 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 25,595,701 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 8,678 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'TargetDate.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 8,678 declarations with no errors. Lean4Lean accepted the same export and reported 7,920 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52499655419) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52500013897) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 027bd913](https://github.com/ProgramComputer/open-math-research/commit/027bd913c25f5aca0ca80e6342c97fd84b50c69c).

[Zenodo DOI 10.5281/zenodo.25749955](https://doi.org/10.5281/zenodo.25749955) archives the 7 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `c71e68b26a24a101a84129ce4d6c8f0ef97ad721469deff1b44054b685301e98`. Use the pinned tools and commands above at that commit to rebuild the proof.

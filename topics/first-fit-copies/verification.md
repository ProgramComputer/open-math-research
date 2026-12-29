# Formal scope of the repeated packing counterexample

[Repeated.Claim](lean/RepeatClaim.lean) negates the absolute upper bound on positive integer data in [§5.1 of the published paper](https://doi.org/10.1007/978-3-031-71033-9_27). Integer instances suffice to refute the general claim. The upper bound against the minimum would hold against every feasible packing.

The algorithm uses indices as identities and concatenates whole copies before scanning bins in opening order. A bin must have room and lack the current index. [Repeated.resolution](lean/Resolution.lean) uses kernel computation to verify item sizes, both occurrences of every item, capacities, the distinctness of identities in each comparison bin and the two counts. At capacity 83 the algorithm uses 34 bins. A legal packing uses 24. Multiplication gives $272>264$.

The general construction in [Theorem 1](paper.pdf#page=2), optimality by total volume and the interpretation in terms of electricity allocation are written arguments. The finite disproof requires only the feasible comparison. The two Python checks are independent of the Lean proof.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/first-fit-copies.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/first-fit-copies"
USE_MATHLIB_CACHE=1 bash topics/first-fit-copies/lean/verify.sh "$out"
cmp topics/first-fit-copies/statement.txt "$out/statement.log"
cmp topics/first-fit-copies/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Repeated.resolution : Repeated.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52467777823) at [039f977e](https://github.com/ProgramComputer/open-math-research/commit/039f977e7e0176e425a2da02194d515ea629b0ec) built all 2 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 1,784,461 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 942 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Repeated.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 942 declarations with no errors. Lean4Lean accepted the same export and reported 785 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52468903116) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52469162442) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 1d8e6514](https://github.com/ProgramComputer/open-math-research/commit/1d8e65140b1359db35370c4e2f1c09c1708009b8).

[Zenodo DOI 10.5281/zenodo.25743699](https://doi.org/10.5281/zenodo.25743699) archives the 2 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `2caabaf6843f6dacd79dc21e11ccdf33f11c02726dfce043ce4e1e37d0bd3c8b`. Use the pinned tools and commands above at that commit to rebuild the proof.

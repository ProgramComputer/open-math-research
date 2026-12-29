# Verification of the sorted repeated packing counterexample

[Decreasing.Claim](lean/DecreasingClaim.lean) asks for an admissible instance and a feasible packing with $9\mathrm{FFD}_k>11b+6$, where $b$ is the comparison bin count. This implies failure against the optimum in [§5.2](https://arxiv.org/pdf/2605.12812v1#page=15), since the optimum is at most $b$.

The claim module specifies ordering, capacities, nonrepetition of each identity within a bin and the required multiplicities. Its algorithm folds over sorted passes. Each pass reads the original indices in order and searches all bins starting with the earliest one.

[Decreasing.resolution](lean/Resolution.lean) verifies that the twelve-copy input is sorted and admissible, constructs five paired bins and two groups of seven bins with one omitted unit each, checks feasibility, computes the algorithm's count of 24, and proves the strict excess. All closed computations use kernel reduction. No optimality oracle is used.

The volume lower bound proving exact optimality, the independence of tie orders and the general cyclic construction are on paper. The [independent script](independent.py) checks finite instances separately from the proof.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/sorted-passes.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/sorted-passes"
USE_MATHLIB_CACHE=1 bash topics/sorted-passes/lean/verify.sh "$out"
cmp topics/sorted-passes/statement.txt "$out/statement.log"
cmp topics/sorted-passes/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Decreasing.resolution : Decreasing.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52468929645) at [2a2702dd](https://github.com/ProgramComputer/open-math-research/commit/2a2702dd0cdb671dc7479138c4b74856042e4190) built all 2 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 1,576,261 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 822 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Decreasing.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 822 declarations with no errors. Lean4Lean accepted the same export and reported 696 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52470124731) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52470344086) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 062c7bb7](https://github.com/ProgramComputer/open-math-research/commit/062c7bb79ea03f06cc17a2251155686faf2ab522).

[Zenodo DOI 10.5281/zenodo.25743919](https://doi.org/10.5281/zenodo.25743919) archives the 2 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `9c6295039efbecaa79ef75471dedb6e9dd1a56408f28122a4ceb6b199ab31b08`. Use the pinned tools and commands above at that commit to rebuild the proof.

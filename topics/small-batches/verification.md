# Verification of the greedy batching counterexamples

[Proposition 2](paper.pdf#page=2) disproves the [1992 small-volume conjecture](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=32). This universal guarantee would apply in particular to integral data and unit processing times. Every job meets the strict cap in §6, so both source conventions are covered.

The [independent specification](lean/BatchClaim.lean) represents jobs by distinct natural identifiers. It checks positive data and the strict cap by integer inequalities. The sorted concatenation of the batches must be the list of original job identifiers. Every batch is nonempty, respects capacity and belongs to one family. All jobs are available at time zero. The objective sums batch weight times completion position from one. Dividing both costs by a common positive normalizer gives the same ratio.

For the [§4.1 algorithm](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=16), `pack` orders each family by decreasing weight per volume using cross multiplication. `place` tries the batches in creation order. `sequence` sorts all batches by decreasing weight since all processing times equal one. At equal density within a family, jobs in these examples have identical size and weight. Exchanging tied batches has no effect on cost.

The [proof](lean/Resolution.lean) constructs the two job sets and feasible alternatives. The kernel checks both schedules in each instance and the strict inequalities. `viaComparison` minimizes over the inhabited set of feasible natural costs and proves that an optimal plan violates the bound. The conclusion quantifies over an actual optimum. It does not require the comparison plan itself to be optimal.

The [independent checker](independent.py) further establishes optimality of both comparison plans. This stronger claim and the sharp supremum in Theorem 1 of the paper are outside the Lean statement.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/small-batches.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/small-batches"
USE_MATHLIB_CACHE=1 bash topics/small-batches/lean/verify.sh "$out"
cmp topics/small-batches/statement.txt "$out/statement.log"
cmp topics/small-batches/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Batching.resolution : Batching.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52458734052) at [b328a1ef](https://github.com/ProgramComputer/open-math-research/commit/b328a1efa2226a9dd2e6cc80e40d5357eac726e9) built all 2 Lean files with the locked dependencies. A local prototype used a sorting implementation that did not reduce in the kernel. Structural insertion sort fixed that problem. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 402,197 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 849 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Batching.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 849 declarations with no errors. Lean4Lean accepted the same export and reported 690 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52459574129) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52459787608) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 3a09dc8e](https://github.com/ProgramComputer/open-math-research/commit/3a09dc8e9704c61928025345062bbfbc470b2db2).

[Zenodo DOI 10.5281/zenodo.25741144](https://doi.org/10.5281/zenodo.25741144) archives the 2 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `591f39e63419a29b401c79bf391b65acfbdcaae3482af4fedf246ea0fdf3c89c`. Use the pinned tools and commands above at that commit to rebuild the proof.

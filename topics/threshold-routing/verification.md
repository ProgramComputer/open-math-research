# Verification of the admission threshold theorem

[Routing.Claim](lean/RoutingClaim.lean) specifies the [§5.2 conjecture](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=11) using the event weights and decision rules in §3. The prose conjecture concerns existence of an optimal policy. Equation (10) on p. 12 repeats a comparison in both author copies. We use the admission test from equation (3) on p. 6.

[Routing.resolution](lean/Resolution.lean) derives a stationary cutoff from the system parameters and discount factor. It uses the same cutoff at every initial state. The permitted competitors can depend on the epoch and occupancy. The score at factor one is expected total reward divided by horizon length. For every positive tolerance the cutoff achieves an eventual lower bound within that tolerance of its value and **all** competitors satisfy the corresponding eventual upper bound. The latter includes the cutoff itself, proving convergence. A competitor need not have a limiting average.

Lean starts with the uniformized model. It does not derive uniformization from continuous time. The additional actions and information allowed in the paper are outside `Routing.Claim`. The formal proof obtains the Bellman equation directly by [normalization and perturbation](lean/Existence.lean). It then uses the [right boundary calculation](lean/RightEdge.lean), the [grid crossing argument](lean/GridPaths.lean) and [finite reward comparisons](lean/PolicyLimit.lean).

The [blind mathematical review](blind-review.md) checked the repair to the initial existence argument. A [second independent review](manuscript-review.md) checked the revised reasoning, numerical example, PDF and formal scope. All reviews were agent-assisted.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/threshold-routing.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/threshold-routing"
USE_MATHLIB_CACHE=1 bash topics/threshold-routing/lean/verify.sh "$out"
cmp topics/threshold-routing/statement.txt "$out/statement.log"
cmp topics/threshold-routing/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Routing.resolution : Routing.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52473173039) at [b37e8b5d](https://github.com/ProgramComputer/open-math-research/commit/b37e8b5de80544188e71e5ee02cc0be7e96b9747) built all 17 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 29,779,315 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 9,073 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Routing.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 9,073 declarations with no errors. Lean4Lean accepted the same export and reported 8,286 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52473786075) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52474114785) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 47ad13e7](https://github.com/ProgramComputer/open-math-research/commit/47ad13e7b4b4a5fdc0830d1c0de95b75ca5bf5f1).

[Zenodo DOI 10.5281/zenodo.25744675](https://doi.org/10.5281/zenodo.25744675) archives the 17 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `fe490f655d35cfb24b8a567dc8275ea4e1bbbdf0cf749edf0b81e6e7e04e8725`. Use the pinned tools and commands above at that commit to rebuild the proof.

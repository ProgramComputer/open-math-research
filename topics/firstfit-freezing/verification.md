# Verification of the FirstFit bound

[Booking.resolution](lean/Resolution.lean) proves [Booking.Claim](lean/BookingClaim.lean). The target is the upper-bound question of [Abels, Anapolska and Büsing, §5 after Corollary 17](https://doi.org/10.1007/s00236-026-00543-0), also on [pp. 15–16 of v5](https://arxiv.org/pdf/2402.18469v5#page=15).

## Coverage

Give each arriving job its index and its original finite offer. In the model of [§1.3 and Algorithm 1](https://arxiv.org/pdf/2402.18469v5#page=3), the old placement is injective on the accepted set, and the clock immediately before the move is the time of the new arrival. For the final post-move clock one can repeat the last time. This represents simultaneous timestamps in arrival order. All advertised slots of the arrival are in the future.

A path starts at a future offer of the incoming job. Each extension goes through the old owner of the last slot to another feasible future slot. Slots must be fresh, which also prevents visiting an old owner twice. The updates record the final effect of flipping the path. A free endpoint gives an augmentation. The rejection case requires no such path, and acceptance minimizes the number of old jobs on a path. This allows every tie rule including the earliest terminal slot. Each recorded state is feasible, as required of schedules. Assignments outside the accepted set have no effect.

The cost counts actual changes on old jobs, including repeated changes in different steps. The bound holds for the final accepted population and all admissible integer exponents. Since one arrival adds at most one job, Corollary 3 follows by choosing the least exponent covering the input size. The proof permits reusing a label after rejection, though distinct labels suffice for every run in the paper. The larger model with adversarial resets and arbitrary shrinkage is proved on paper only.

## From the proof to the files

1. [Paths](lean/Paths.lean) bounds the number of changed assignments by path cost. Old jobs can only move between future slots. The neighborhood of a frozen job is the singleton containing its appointment.
2. [Surplus](lean/Surplus.lean) maximizes a thresholded score. Truncating negative scores to zero in natural arithmetic leaves the maximum unchanged. At zero the proof explicitly selects the empty set. Feasibility bounds the maximum by the accepted population.
3. [Reach](lean/Reach.lean) builds nested reachable sets, storing paths within them and extending only to new slots. The integer growth inequality gives a doubling after each block of $k$ steps.
4. [Budget](lean/Budget.lean) derives shrinking neighborhoods from the clock and the actual path. Before a long augmentation the new offer is confined to the slots of the maximizing group. The reserve starts at $mL$ and adds $L$ times the surplus at each doubling scale. It increases by at least the number of changes.
5. [Resolution](lean/Resolution.lean) sums the increments by induction over runs and uses feasibility at the final state.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/firstfit-freezing.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/firstfit-freezing"
USE_MATHLIB_CACHE=1 bash topics/firstfit-freezing/lean/verify.sh "$out"
cmp topics/firstfit-freezing/statement.txt "$out/statement.log"
cmp topics/firstfit-freezing/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Booking.resolution : Booking.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52446345357) at [93d3fdf7](https://github.com/ProgramComputer/open-math-research/commit/93d3fdf723358a6a9bfe9b369d24cc44382edd44) built all 6 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 8,651,093 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 5,522 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Booking.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 5,522 declarations with no errors. Lean4Lean accepted the same export and reported 5,011 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52447292033) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52447541993) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 034d3016](https://github.com/ProgramComputer/open-math-research/commit/034d30160377e01022b2901a009be581f0e3eb6a).

[Zenodo DOI 10.5281/zenodo.25738497](https://doi.org/10.5281/zenodo.25738497) archives the 6 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `59eaacdfc774caf061f6e056fb19926b7ef1b0309dc78097a671c3c881cdbb8c`. Use the pinned tools and commands above at that commit to rebuild the proof.

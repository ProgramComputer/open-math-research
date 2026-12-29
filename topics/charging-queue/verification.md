# Formal verification of the queue gap

[EV.resolution](lean/Resolution.lean) proves [EV.Claim](lean/EVClaim.lean) for a concrete instance of the [January 2013 preprint, §IV.D, Conjecture 1](https://arxiv.org/pdf/1301.2457v1#page=5). The claim asserts that the minimum queue is one with both decisions and nine eighths under (25), with a strict gap. The [source comparison](sources.md) explains the limit of this conclusion.

## From the model to the formal statement

- A slot, battery capacity and vehicle demand each have size one. One vehicle arrives per slot. The two state coordinates are queue and stock. The controller also receives the observed refill and price. The initial state including the constant arrival rate is $(1,1,0,0,1)$ in the paper's order. The recurrence applies a refill after the withdrawal. Each later pair of independent draws is averaged over the four equally likely outcomes.
- The law of any feasible action conditional on its history has finite support. Each coordinate has finitely many integer choices. Arbitrary real probabilities are allowed. Conditioning on the finite histories also covers policies with persistent private randomness. Values on zero-probability histories can be chosen arbitrarily from the legal moves. The slot number is the history length.
- A cap on the limsup of expected averages is an eventual upper bound with every positive tolerance. The definition multiplies by the positive horizon. Ignoring the horizon zero changes no eventual statement. The upper witnesses attain the caps and any competing policy with a smaller limsup would violate the lower bounds.

## Proof modules

1. [Bounds](lean/Bounds.lean) proves that a fixed terminal constant vanishes under averaging. Each slot has at least one vehicle.
2. [Drift](lean/Drift.lean) proves the capped potential inequality for every feasible greedy action. The induction conditions on the whole past and sums over both the draws and the action law. The expected queue plus bill over $n$ slots is at least $2n-22$.
3. [Policies](lean/Policies.lean) turns each deterministic rule into a lottery. Its upper-bound certificate only needs the reachable set, closure and a conditional inequality. The initial fixed draw is handled separately.
4. [Resolution](lean/Resolution.lean) checks the four certificates and combines them with the lower bounds. For the flexible bill, adding three makes the potential nonnegative and the bound uses $7/8$. The sharper $5/6$ limiting bill, the separate limiting expenditures and the liminf form of the lower bound appear in the written proof. The formal conclusion specifies the two attained queue optima. The witnesses are stationary by construction.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/charging-queue.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/charging-queue"
USE_MATHLIB_CACHE=1 bash topics/charging-queue/lean/verify.sh "$out"
cmp topics/charging-queue/statement.txt "$out/statement.log"
cmp topics/charging-queue/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS EV.resolution : EV.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52442786024) at [d6b3f4f2](https://github.com/ProgramComputer/open-math-research/commit/d6b3f4f241df46a7c58617c4a881fcd6a38dc179) built all 5 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 28,292,405 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 8,690 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'EV.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 8,690 declarations with no errors. Lean4Lean accepted the same export and reported 7,927 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52443510367) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52443788221) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 98c934ef](https://github.com/ProgramComputer/open-math-research/commit/98c934efb61b373249ce751cb456db5cb9b90458).

[Zenodo DOI 10.5281/zenodo.25737920](https://doi.org/10.5281/zenodo.25737920) archives the 5 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `0a05223a855f00e8b1836535b4e2080bb525b4a65415c85b5dad2d121f5d1294`. Use the pinned tools and commands above at that commit to rebuild the proof.

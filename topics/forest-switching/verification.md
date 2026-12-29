# Verification of the two forest switching counterexamples

Van Oyen and Teneketzis [§3.2, p. 482](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=10) describe an increasing incentive to switch to a longer queue. Our formal reading concerns actual destination choices, conditional on the last queue and all other lengths. At the conflicting states the current queue is empty.

## Formal scope

The separately exported [Forest.Claim](lean/ForestClaim.lean) conjoins two counterexamples to that monotonicity, each on a single optimal path with a specified initial state. [Forest.resolution](lean/Resolution.lean) proves both. In the [original model](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=5), a service list fixes all decisions for deterministic times. Every feasible list is an admissible schedule. A deterministic stationary policy must follow its list at every visited state. The Lean statements exclude every such optimal policy satisfying the upward rule.

1. For objective (2.1), [Discount](lean/Discount.lean) proves the holding integral identity and exact scaling of the cost at discount rate $\log 2$. [Tree](lean/Tree.lean) checks every feasible branch up to a nonnegative-cost cutoff. [Choices](lean/Choices.lean) compares the two forced decisions.
2. For (2.2), [DelayClaim](lean/DelayClaim.lean) uses the product of the constant holding rate and the time until service completion, including any setup delay. [DelaySteps](lean/DelaySteps.lean) proves the recursion for suffix bounds. Each [table entry](lean/DelayTable.lean) checks every available action against a previously verified bound and proves the other queues empty. On the winning list, equality also forces the entire remaining suffix. [DelayProof](lean/DelayProof.lean) deduces the strict comparison and policy contradiction. The generator has no role in the kernel checks.

The infinite families, counting feasible lists, attaining the runner-up costs and the observation about randomized policies are outside Lean. The [blind review](blind-review.md) compares these scopes.

## Additional reproducibility checks

From this directory with Python 3.10 or later and assertions enabled, run `python3 trajectory.py` for an independent enumeration using service positions. To check the generated proof without changing it, run

~~~sh
python3 -c "from pathlib import Path; import table; assert table.emit() == Path('lean/DelayTable.lean').read_text()"
~~~

Successful comparison is silent. The initial fee-only build stopped at an unnecessary tactic combinator. [The corrected build](https://github.com/ProgramComputer/open-math-research/actions/runs/52481511517) passed before the statement was enlarged to include the delay model. The following audit covers the combined statement.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/forest-switching.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/forest-switching"
USE_MATHLIB_CACHE=1 bash topics/forest-switching/lean/verify.sh "$out"
cmp topics/forest-switching/statement.txt "$out/statement.log"
cmp topics/forest-switching/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Forest.resolution : Forest.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52482095036) at [1d37b024](https://github.com/ProgramComputer/open-math-research/commit/1d37b024bb6a88bfa8b3f6560c08c05f90c36a04) built all 9 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 180,144,816 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 40,062 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Forest.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 40,062 declarations with no errors. Lean4Lean accepted the same export and reported 38,206 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52483183910) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52483828409) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 8b1e6479](https://github.com/ProgramComputer/open-math-research/commit/8b1e6479a936f6f8a65ce881e0671b44fe73762e).

[Zenodo DOI 10.5281/zenodo.25746890](https://doi.org/10.5281/zenodo.25746890) archives the 9 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `440c1e49f7928592d23f36ce16c756bcd669f1667cfdb2a76ced98955ec81a05`. Use the pinned tools and commands above at that commit to rebuild the proof.

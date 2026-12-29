# Formal verification of the multistate obstruction

[Monitor.resolution](lean/Resolution.lean) proves [Monitor.Claim](lean/MonitorClaim.lean). This disproves the proposed extension of [Definition 6, §VII.B, p. 16](https://arxiv.org/pdf/2102.06384v2#page=16). The single-arm requirement is [Definition 1, p. 5](https://arxiv.org/pdf/2102.06384v2#page=5). The formalization uses the dated preprint. The [journal article](https://doi.org/10.1109/TIT.2022.3177891) is indexed, but we could not check the corresponding printed page independently.

## Comparison with the model

- The source uses columns. The specification uses row vectors and three strictly positive transition rows. The observation has the current belief as its probability law and resets the next belief to the reported row. A passive action multiplies the belief by the matrix. The focus is the third row after two further passive steps.
- The charge is incurred on observation. The recursion adds expected costs using the beginning-of-slot belief as in (15). The end-of-slot convention in (2) changes only a bounded endpoint term.
- A regular comparator is constant in a relative open box about each equilibrium, as on page 6 of the source. Its expected average converges to the same value from every initial belief. The formal inequalities clear the positive horizon in the definition of convergence.
- An optimum must do at least as well as every such comparator. The predicate for a best policy imposes only that necessary condition. At each price the theorem exhibits an admissible comparator and excludes any deterministic stationary policy that takes the wrong action and matches or beats the comparator even from one initial belief. The excluded policies need no regularity condition. This rules out nesting even with arbitrary tie choices. One arm suffices to violate Definition 1.
- The universal claim permits quadratic uncertainty. Lean proves its nonnegativity and concavity. The [paper](paper.pdf) also proves a Shannon example, randomized and almost-sure conclusions, recurrence, rates and perturbations. These additions lie outside the formal statement.

## Lean proof

1. [Geometry](lean/Geometry.lean) verifies the model and extends three drift tests to the full image of the simplex after four transitions.
2. [Costs](lean/Costs.lean) sums one-step inequalities over arbitrary finite horizons. A fixed additive error vanishes in the average.
3. [Service](lean/Service.lean) stops at the first observation or charges for a forced final observation. The tail test bounds the effect of adding one more possible waiting slot.
4. [Comparison](lean/Comparison.lean) proves convergence, the equilibrium condition from a coordinate bound, and the strict exclusion criterion.
5. [Prices](lean/Prices.lean) verifies the rational certificates at both prices. The benchmark is passive only on the proper initial segments of the three reset paths. It observes within four slots. The shifted lower comparison uses a five-slot cap. Section 7 of the paper explains the choice of bias and gain. Lean checks the resulting inequalities directly.
6. [Resolution](lean/Resolution.lean) derives both forced actions and contradicts inclusion of the passive sets.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/monitoring-index.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/monitoring-index"
USE_MATHLIB_CACHE=1 bash topics/monitoring-index/lean/verify.sh "$out"
cmp topics/monitoring-index/statement.txt "$out/statement.log"
cmp topics/monitoring-index/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Monitor.resolution : Monitor.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52445488117) at [25efb1b1](https://github.com/ProgramComputer/open-math-research/commit/25efb1b1cb67a81bff43deac73e152a3ad517451) built all 7 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 29,751,470 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 8,434 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Monitor.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 8,434 declarations with no errors. Lean4Lean accepted the same export and reported 7,705 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52446217784) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52446499834) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 9b6ffe2f](https://github.com/ProgramComputer/open-math-research/commit/9b6ffe2f3af93dad98890d8c9ebae72abab9e49d).

[Zenodo DOI 10.5281/zenodo.25738319](https://doi.org/10.5281/zenodo.25738319) archives the 7 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `efb0e4ebefe2087c9742619f9fc8ffa952f4313e79814e196d86e130e4d8a821`. Use the pinned tools and commands above at that commit to rebuild the proof.

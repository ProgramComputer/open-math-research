# Verification of the two-facility social-cost theorem

The [separate specification](lean/FacilityClaim.lean) encodes the [original model, §2](https://arxiv.org/pdf/2610.18006v1#page=3) and imports the [factor](lean/FacilityRate.lean). Each agent belongs to exactly one approval group. A deterministic rule returns two distinct sites. Strategyproofness compares any unilateral change of report, with costs computed at the true point. The lottery is fixed before the reports. The expected cost bound holds against every feasible pair, so a zero optimum requires zero expected cost.

The [resolution](lean/Resolution.lean) proves both directions for each population of at least two. The upper bound uses finite lotteries even for infinite metric spaces. For every smaller factor the lower bound produces a finite counterinstance. On that instance there are only finitely many report profiles, outcomes and deterministic tables. Collecting probability by table therefore also rules out arbitrary random seeds.

- [Strategies](lean/FacilityStrategies.lean), [pair choice](lean/FacilityPair.lean), [mixed weights](lean/FacilityMixed.lean) and the [upper bound](lean/FacilityUpper.lean) construct the lottery and prove its guarantee.
- [Voting](lean/Voting.lean) derives the decisive-voter implication on a rule's actual range. [Star](lean/Star.lean) supplies the finite metric. [Tests](lean/Tests.lean), [aggregation](lean/Aggregate.lean) and the [lower bound](lean/Lower.lean) rule out a smaller ratio.

The [paper](paper.pdf) gives the elementary parity simplifications of the formal ceiling-and-floor expression. The formal claim uses that expression directly.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/truthful-pair.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/truthful-pair"
USE_MATHLIB_CACHE=1 bash topics/truthful-pair/lean/verify.sh "$out"
cmp topics/truthful-pair/statement.txt "$out/statement.log"
cmp topics/truthful-pair/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS TwoFacility.resolution : TwoFacility.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52457778214) at [03492254](https://github.com/ProgramComputer/open-math-research/commit/034922541a998e7bca564fc32b68643bc9f4215c) built all 28 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 28,458,010 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 11,043 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'TwoFacility.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 11,043 declarations with no errors. Lean4Lean accepted the same export and reported 10,192 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) judged an anonymized mathematical argument before inspecting the Lean source. The manuscript also received a readability review. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52458553252) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52458833656) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 21907369](https://github.com/ProgramComputer/open-math-research/commit/219073695043250a8c8374c84de6594ff7ac1f95).

[Zenodo DOI 10.5281/zenodo.25740992](https://doi.org/10.5281/zenodo.25740992) archives the 28 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `eefc5bd936d113f3476e733df5228b5377dff7297cdb8112f1a78c91a16d9b05`. Use the pinned tools and commands above at that commit to rebuild the proof.

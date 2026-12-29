# Verification of the quadratic price

[Congestion.resolution](lean/Resolution.lean) proves [Congestion.Claim](lean/CongestionClaim.lean). The target is the quadratic case of [Christodoulou and Gairing, §5, p. 10:13](https://dl.acm.org/doi/epdf/10.1145/2841229#page=13).

## Coverage

The first conjunct bounds the cost of every weakly dominant pure profile against every feasible comparison profile. The second constructs a game on 326 players with a positive-cost optimum and equality. Together these give the exact price for finite resource sets. The specification excludes the minimum player count, strict dominance, the seven-player example, infinite resource sets and degrees above two.

An action is a Boolean membership function on resources. Legality is player specific. In the upper bound, the legal dominant profile itself witnesses that each action family is nonempty. The load used for a tested resource is one plus the number of opponents using it. A player pays only on resources in the tested action. Hence changing her entry of the opponents' profile has no effect. The cost uses exactly the coefficients of powers zero, one and two. The optimum in the construction is compared with every legal profile.

## From strategies to the ratio

1. [Moments](lean/Moments.lean), [Load](lean/Load.lean) and [Users](lean/Users.lean) sum independent choices over the Boolean cube. [Tests](lean/Tests.lean) evaluates the first two moments after excluding the tested player. [Aggregate](lean/Aggregate.lean) rearranges sums over players, resources and powers.
2. [SlackDefs](lean/SlackDefs.lean), [SlackPoly](lean/SlackPoly.lean) and [Slack](lean/Slack.lean) prove the resource inequality with arbitrary overlap. [Upper](lean/Upper.lean) combines three nonpositive sums.
3. [Orbit](lean/Orbit.lean) builds the two-action game from all relabelings. [Patterns](lean/Patterns.lean) uses opposite ends of the player order to obtain disjoint sets of the required sizes. The costs in the paper are multiplied by the common positive factor $326!$.
4. [Bernstein](lean/Bernstein.lean) separates levels of the Boolean cube by evaluating a reweighted sum at two scales. [Indifference](lean/Indifference.lean) inducts on the number of true bits. A true bit can be switched off for that player's own comparison. All false positions have the same difference by symmetry, so the zero sum forces that difference to vanish. [Dominance](lean/Dominance.lean) applies this reasoning to all opponent profiles.
5. [Resolution](lean/Resolution.lean) applies the upper bound to the constructed dominant profile and an arbitrary legal profile. Equality at the stated comparison profile then proves optimality.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/quadratic-dominance.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/quadratic-dominance"
USE_MATHLIB_CACHE=1 bash topics/quadratic-dominance/lean/verify.sh "$out"
cmp topics/quadratic-dominance/statement.txt "$out/statement.log"
cmp topics/quadratic-dominance/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Congestion.resolution : Congestion.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52450052819) at [4577e7a0](https://github.com/ProgramComputer/open-math-research/commit/4577e7a093b6bbac6358e51fef2f9d876c2343ed) built all 16 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 29,318,128 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 11,612 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Congestion.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 11,612 declarations with no errors. Lean4Lean accepted the same export and reported 10,739 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52450462577) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52450758981) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 1a3fe44c](https://github.com/ProgramComputer/open-math-research/commit/1a3fe44c0fc7abf549c660af5c660d0fdab66421).

[Zenodo DOI 10.5281/zenodo.25739093](https://doi.org/10.5281/zenodo.25739093) archives the 16 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `04cc363e56d3763cd3b97db406ed0966633a49e5bd03eb8e6c8bc70682647fd3`. Use the pinned tools and commands above at that commit to rebuild the proof.

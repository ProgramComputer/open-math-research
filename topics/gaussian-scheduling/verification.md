# Verification of the Gaussian scheduling disproof

## Statement and coverage

[Sensor.resolution](lean/GaussianResolution.lean) proves [Sensor.Claim](lean/GaussianClaim.lean). The target is the global optimality conjecture for max scheduling and mean estimation in [Vasconcelos and Mitra, Remark 3, p. 235](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4). A separate agent [specified the claim](statement-comparison.md) directly from the published packet and risk definitions before seeing the proposed construction. The source of that statement has SHA-256 24e174396d6dcf91423fc2b85e36b612b449fe02d285c58ae545737de0c59767.

Lean checks all of the following.

1. The [packet](lean/GaussianClaim.lean) consists of the chosen index and the actual selected reading. The estimator takes only this packet. The Boolean value true represents index 1.
2. The [new scheduler and estimator](lean/GaussianPolicy.lean) and the two benchmark maps are measurable. The competitors agree with the benchmark outside the square. Inside, exchanging the two coordinates gives the two complementary omitted-coordinate errors.
3. Both weighted losses are [integrable](lean/GaussianIntegrability.lean). The risk is the integral over the plane for the joint density of two independent standard normals. The [moments](lean/GaussianMoments.lean) and [comparison](lean/GaussianComparison.lean) give a strict risk decrease with cutoff $1/4$ and missing magnitude estimate $1/8$.

This suffices for a counterexample to the universal claim. The identification of the soft estimator at zero correlation, the numerical margin, the general density theorem, the sharp uniform-square result and the $0.3022$ bound are written arguments. The [rational check](review/compare.py) evaluates the two finite sums in Proposition 6. It is separate from Lean.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/gaussian-scheduling.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/sensor"
USE_MATHLIB_CACHE=1 bash topics/gaussian-scheduling/lean/verify.sh "$out"
cmp topics/gaussian-scheduling/statement.txt "$out/statement.log"
cmp topics/gaussian-scheduling/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Sensor.resolution : Sensor.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, 4.37.1 was the latest stable Lean release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52432341114) on [9d0c942c](https://github.com/ProgramComputer/open-math-research/commit/9d0c942c2314730927557731d20e9803e05a6045) compiled the six proof modules and the pinned dependencies. Earlier draft runs exposed Lean syntax and rewriting errors. The final case split handles sign equality in both orders.

The [statement export](statement.txt) matched the first 180,512,470 bytes of the solution export. The [export audit](export.json) checked the theorem type and found 48,197 reachable declarations out of 48,197. Lean reported the same three axioms as the dependency audit.

~~~text
'Sensor.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's own kernel accepted the proof. Nanoda checked 48,197 declarations with no errors. Lean4Lean accepted the export and reported 46,218 declarations under its counting convention. There were no additional axioms.

The [blind review](blind-review.md) checked the anonymized manuscript and then compared the formal statement and proof with the source. The reviewer independently reconstructed the quantitative bound. The review was agent-assisted. The coordinator checked the rendered six-page PDF and the citation links. The research and publication workflows compare the final exports with both reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52433130065) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52433633211) reproduced the statement export, full export digest, axiom report and all three kernel outcomes. The released sources correspond to [commit ccdb36fd](https://github.com/ProgramComputer/open-math-research/commit/ccdb36fd50b408d553acf96ab0b0ad1f8a430b79).

[Zenodo DOI 10.5281/zenodo.25736322](https://doi.org/10.5281/zenodo.25736322) archives the six Lean modules. An independent agent downloaded the public ZIP, checked the local import closure and compared every module byte for byte with the published commit. The archive SHA-256 is `8b076453ff504b71d49862065f1338f585ae945189113c4575ccca7e34610ea0`. To rebuild, use the pinned tools at that commit and the commands above.

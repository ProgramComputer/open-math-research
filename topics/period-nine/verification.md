# Verification of the period-nine optimum

[OpenClaim.lean](lean/OpenClaim.lean) specifies the two rules of [Example 7](https://papers.tinbergen.nl/10036.pdf#page=13) and the cycle in the [journal abstract](https://doi.org/10.1017/S0269964811000039). [Resolution.lean](lean/Resolution.lean) proves `Machine.resolution : Machine.Claim` for every initial distribution. Work earns a unit in the good state before the transition. Neither rule uses feedback.

* The model uses the two probabilities of moving to good from the respective states. The complementary entries are determined. The total is the sum of the expected rewards from the successive state distributions.
* [Lines](lean/Lines.lean) defines the eleven functions. [Bellman](lean/Bellman.lean) bounds the scaled excess reward plus each terminal line, simultaneously, on every action sequence. [Periodic](lean/Periodic.lean) telescopes the nine exact identities starting at any initial good probability.
* The [conclusion](lean/Resolution.lean) proves a uniform finite upper bound for every sequence and for any finite law on sequences at each horizon. It proves a matching lower bound within a constant on the proposed word. Lean expresses the liminf as the least upper bound of all eventual lower bounds on the expected averages. The cycle attains it and no other schedule can have a larger liminf.

This checks Theorem 1 in the transition-matrix model. Interpreting random words by conditioning on prefixes is a mathematical identification. The proof needs no probability space on infinite trajectories and does not construct one. The strict numerical margin in Lemma 2, the pattern characterization in Theorem 3 and the perturbation result in Corollary 4 are proved on paper.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/period-nine.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/period-nine"
USE_MATHLIB_CACHE=1 bash topics/period-nine/lean/verify.sh "$out"
cmp topics/period-nine/statement.txt "$out/statement.log"
cmp topics/period-nine/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Machine.resolution : Machine.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52492476254) at [8cb94537](https://github.com/ProgramComputer/open-math-research/commit/8cb94537199068d728336143c028921bf52aab20) built all 5 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 28,569,807 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 9,075 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Machine.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 9,075 declarations with no errors. Lean4Lean accepted the same export and reported 8,260 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52492999335) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52493308129) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 70be7cb5](https://github.com/ProgramComputer/open-math-research/commit/70be7cb55028ac124680511fa5cb56dd47eb3c1b).

[Zenodo DOI 10.5281/zenodo.25748526](https://doi.org/10.5281/zenodo.25748526) archives the 5 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `fda6c52c131dd43df5baec19d02db88ee4e205c8e51e36c9d0955205b08f89a6`. Use the pinned tools and commands above at that commit to rebuild the proof.

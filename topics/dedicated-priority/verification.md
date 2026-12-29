# Dedicated priority in the discounted model

[Dedicated.Claim](lean/PriorityClaim.lean) specifies the priority violation for the uniformized model of [Saghafian and Veatch, §II, equations (1)–(4)](https://doi.org/10.1109/TAC.2015.2454771). [PriorityModel](lean/PriorityModel.lean) has unbounded job counts, the entire feasible action set and a stationary state-to-action rule. The objective is the supremum of expected discounted finite-horizon costs. Weights are rates in units of $1/10000$. Their sum is 101003. The continuation denominator is 111003 after discounting.

- [Certificate](lean/Certificate.lean) defines the comparison rule and the integer bounds. The proof at binary states enumerates every feasible action using kernel arithmetic. The lower function is raised to zero at the empty state.
- [Exterior](lean/Exterior.lean) proves the bounds outside that set, including a uniform linear upper bound for all policies.
- [Scaling](lean/Scaling.lean) connects the integers to real costs and proves monotonicity and the translation formula for one step.
- [Horizons](lean/Horizons.lean) proves boundedness of finite-horizon costs and a geometric lower error estimate. [Resolution](lean/Resolution.lean) applies the stronger inequality on the disputed first action and passes to the exact infinite-horizon gap.

An exploratory proof at a fixed horizon hit an elaborator recursion limit. Proving the bound for variable horizon and then taking arbitrarily small error removed this problem and gave the full paper constant. Continuous-time uniformization and the application of the authors’ stability theorem to the checked load inequalities are on paper. No steady-state assertion is made.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/dedicated-priority.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/dedicated-priority"
USE_MATHLIB_CACHE=1 bash topics/dedicated-priority/lean/verify.sh "$out"
cmp topics/dedicated-priority/statement.txt "$out/statement.log"
cmp topics/dedicated-priority/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Dedicated.resolution : Dedicated.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52464199378) at [6659f818](https://github.com/ProgramComputer/open-math-research/commit/6659f81877302a2f5011ef3657d1d2c229d4d9e1) built all 7 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 32,666,941 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 9,239 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Dedicated.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 9,239 declarations with no errors. Lean4Lean accepted the same export and reported 8,457 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52464699862) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52465013786) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit d328d958](https://github.com/ProgramComputer/open-math-research/commit/d328d958aa111dd310ddf52ead140d59f9494744).

[Zenodo DOI 10.5281/zenodo.25742686](https://doi.org/10.5281/zenodo.25742686) archives the 7 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `a032d0796c5db6f44d4ebf86f002eab32f9ae11b86c756dd449618a90a073749`. Use the pinned tools and commands above at that commit to rebuild the proof.

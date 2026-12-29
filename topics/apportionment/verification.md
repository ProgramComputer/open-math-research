# Verification of the six-party impossibility

[Apportion.resolution](lean/Resolution.lean) proves the separately written [Apportion.Claim](lean/ApportionClaim.lean). It rules out a family indexed by all strictly positive integer profiles on six parties and all positive house sizes. Arbitrary values at unused inputs are immaterial. The [source question](https://arxiv.org/pdf/2609.27956v1#page=18) names the two monotonicities. We retain quota and exact coordinate expectations from §3.1. The conclusion on extra zero-vote parties is on paper only.

Every allocation at house size $h$ lies in a finite box with coordinates between $0$ and $h$. The same finite-support description works for joint laws at consecutive houses. Real weights allow irrational probabilities. Quota uses strict distance less than one from the exact share, with the positive denominator cleared. This admits exactly floor and ceiling. Equality of expectations of all test functions identifies each marginal by testing singletons. A single ex-post house-monotone draw as in [Gölz, Peters and Procaccia, §2](https://arxiv.org/pdf/2202.11061v2#page=8) supplies each required pair by projection. The proof needs no joint draw across vote profiles.

1. [House](lean/House.lean) bounds coalition gains by one per new seat, iterates the marginal inequality and bounds excess probabilities by expected excess above a lower bound.
2. [Instances](lean/Instances.lean) checks the five profiles, integer lower quotas, favorable changes of coalition shares and threshold implications. Party indices start at zero in Lean.
3. [Comparison](lean/Comparison.lean) combines the six events pointwise before taking the expectation. For the first pair, its total number of upward roundings minus one equals the excess indicator minus the deficit indicator. This moves the deficit term of the written proof to the left and replaces it on the right by the excess. The left side is then the first three seat counts summed, minus 562.
4. [Resolution](lean/Resolution.lean) combines six upper bounds with that expectation. Clearing denominators gives $637875\le637846$, an impossibility.

The [integer checker](check.py) is separate from the formal proof. Run it with Python 3.9 or later. The [review](blind-review.md) covers the original statement and an independent enumeration.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/apportionment.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/apportionment"
USE_MATHLIB_CACHE=1 bash topics/apportionment/lean/verify.sh "$out"
cmp topics/apportionment/statement.txt "$out/statement.log"
cmp topics/apportionment/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Apportion.resolution : Apportion.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52441923913) at [9819408d](https://github.com/ProgramComputer/open-math-research/commit/9819408db050fa7497ee229e8e8d189d73333fbd) built all 5 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 28,520,171 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 9,679 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Apportion.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 9,679 declarations with no errors. Lean4Lean accepted the same export and reported 8,863 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52442382371) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52442647942) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit a0585c52](https://github.com/ProgramComputer/open-math-research/commit/a0585c520df0ab48d24bd7f9421aa5f759b23884).

[Zenodo DOI 10.5281/zenodo.25737747](https://doi.org/10.5281/zenodo.25737747) archives the 5 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `398de4a8d79a5fd0bea9463bcb0517792f98fb73bca9f5d40ac7b07f02b63b07`. Use the pinned tools and commands above at that commit to rebuild the proof.

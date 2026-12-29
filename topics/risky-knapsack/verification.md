# Verification of the adaptive LP bound

[Risky.Claim](lean/RiskClaim.lean) specifies [Barak and Talgam-Cohen's Remark 2](https://arxiv.org/pdf/2602.24042v2#page=14) by a witness for every adaptive decision tree. There are finitely many items. Each size has an arbitrary real probability law supported on nonnegative values. At every node an untried item has its original law, as the sizes are independent. A node can stop, or insert any untried item. The continuation can depend on the full sequence of outcomes. Every coordinate records the probability of retaining that item at a successful stop. Overflow zeros the whole vector.

The recursive definition uses coordinatewise integrability. With a measurable policy each coordinate is the integral of a bounded measurable function of the future sizes, and hence measurable as a function of the next observation. This follows by backward induction and parameter integration. The definition directly implements the authors' deterministic decision trees in §2. It requires no finite support and no assumption of a common size distribution.

[Risky.fractional](lean/Resolution.lean) gives a vector at capacity $1+1/e$ attaining the tree's expected reward. [Risky.resolution](lean/Resolution.lean) produces a feasible vector at capacity one proving both the conjectured $3/2$ and the sharper $1+1/e$ upper bounds. Thus even taking the supremum over policies cannot exceed the stated multiple of the optimal fractional reward.

Lean directly compares each tree with a feasible fractional solution. It does not construct separate maxima, simulate pre-sampled histories on a product space or average over an external random seed. The seed argument, sharpness, identical-item calculation and nonadaptive bound are proved on paper. The [finite checks](verify.py) are independent of the Lean proof.

During development two builds needed explicit simplification of function applications before rewriting. These were elaboration failures in the proof scripts. The specification did not change.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/risky-knapsack.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/risky-knapsack"
USE_MATHLIB_CACHE=1 bash topics/risky-knapsack/lean/verify.sh "$out"
cmp topics/risky-knapsack/statement.txt "$out/statement.log"
cmp topics/risky-knapsack/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Risky.resolution : Risky.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52470251940) at [1e218a42](https://github.com/ProgramComputer/open-math-research/commit/1e218a4264d278e715e75e94ffcc036b48dcc7b7) built all 5 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 123,252,567 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 27,371 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Risky.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 27,371 declarations with no errors. Lean4Lean accepted the same export and reported 25,844 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52471630405) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52472093838) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 513e91f7](https://github.com/ProgramComputer/open-math-research/commit/513e91f7851590b81a241c485484c5968fad8f5b).

[Zenodo DOI 10.5281/zenodo.25744278](https://doi.org/10.5281/zenodo.25744278) archives the 5 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `0f012f93b4094edc6d98be72125fb29ad865d78e72b40e02fec7c26556cf994a`. Use the pinned tools and commands above at that commit to rebuild the proof.

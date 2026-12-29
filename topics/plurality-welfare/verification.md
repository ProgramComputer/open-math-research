# Verification of the deterministic voting results

[Vote.Claim](lean/VoteClaim.lean) formalizes the deterministic expected-welfare question in [Gonczarowski et al., §6.3](https://arxiv.org/pdf/2306.15657v2#page=11). The [resolution](lean/Resolution.lean) has four clauses.

1. [Uniform](lean/Uniform.lean) proves the strict factor $1+2^{1-m}/(mn)$ times the original bound for every plurality winner.
2. [Sharp](lean/Sharp.lean) proves that for each $n\ge2$ and $c>1/n$, all sufficiently large $m$ have a profile on which no choice guarantees $c$. The two clauses give the bounds underlying the limit in Theorem 1.
3. [ThreeScore](lean/ThreeScore.lean) proves existence of a choice attaining $3/4$ for each profile of nine voters and three alternatives.
4. [Split](lean/Split.lean) gives one profile on which every plurality choice fails at $3/4$ and no alternative succeeds above $3/4$.

The claim quantifies over the output for each input profile. A rule can select the first qualifying alternative in a fixed order. That choice precedes the unknown law. The proof uses no restriction on the computation available to the rule.

## Expected welfare

Lean uses ranks from one through $m$, each exactly once per ballot. The law gives the chance that a utility reaches each threshold. Conditioning on the first of the independent draws gives the recurrence `reach` for at least a given number of successes. The expectation is defined as the supremum over resolutions $N$ of the lower sums with levels $1/N,\ldots,1$. Each outcome contributes its value rounded down, so the error in total welfare is at most $n/N$. The zero resolution contributes zero. [Average](lean/Average.lean) proves the comparison for these expectations and exact evaluation at Bernoulli laws.

This defines expected welfare directly in the threshold model. The explanation identifying it with an integral on a product probability space is on paper. The statement also permits monotone tails without a continuity requirement. Its upper obstructions use actual Bernoulli laws. The explicit tie-breaking rule, the numerical ratio $67/93$, Proposition 3, Corollary 4 and the lottery theorem are on paper.

[Independent review](blind-review.md) compared the claim with the model and checked the arguments including the paper-only extensions. The published proceedings PDF was checked through a browser-accessible index. Direct requests to the proceedings site timed out during local link checking. The manuscript links the same question in the dated preprint, and uses Crossref records for the proceedings and ITCS DOIs.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/plurality-welfare.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/plurality-welfare"
USE_MATHLIB_CACHE=1 bash topics/plurality-welfare/lean/verify.sh "$out"
cmp topics/plurality-welfare/statement.txt "$out/statement.log"
cmp topics/plurality-welfare/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Vote.resolution : Vote.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52475480414) at [3fa222e2](https://github.com/ProgramComputer/open-math-research/commit/3fa222e278a00a2eadc6e2fafff56c3766e3c193) built all 13 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 34,523,080 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 11,276 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Vote.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 11,276 declarations with no errors. Lean4Lean accepted the same export and reported 10,404 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52476194971) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52476566585) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 4c514dd0](https://github.com/ProgramComputer/open-math-research/commit/4c514dd063ec26c65d0290e467cbe6ad4c78886d).

[Zenodo DOI 10.5281/zenodo.25745202](https://doi.org/10.5281/zenodo.25745202) archives the 13 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `07b9cc6533bd52389042ef6a0e2b4188b50c2b4e3333c9c056e9feb611152156`. Use the pinned tools and commands above at that commit to rebuild the proof.

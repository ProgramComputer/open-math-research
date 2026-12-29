# Verification of the omitted 37-site support

[SupportClaim](lean/SupportClaim.lean) independently states the problem for $n=37$, $k=6$, $d=11/64$. It quantifies over real weights on all 37 sites. The objective counts winning six-subsets, equivalent to multiplying the probability by the same positive denominator for every allocation. The two lists are encoded with strict predecessor and parity tests, including real subtraction in the fourth rounded expression. They represent [Conjecture 4.5 in print](https://cs.bme.hu/jh2017/jXaio4T11ygd57.pdf#page=139) and [Conjecture 3.5 in the earlier version](https://arxiv.org/pdf/1505.06984v2#page=5).

[Split](lean/Split.lean) gives the bijection with pairs of subsets inside and outside the support. [Counts](lean/Counts.lean) converts the strict mass test into an integer test and derives the hypergeometric count from the sample space. [Resolution](lean/Resolution.lean) checks the feasible allocation, exclusion from both lists and strict gap with kernel arithmetic. This settles both list claims. The other finite example and infinite family in the paper are outside the formal theorem.

The first hosted run built the modules but lacked the command to print the axiom report. The audit stopped at that required check. The only Lean edit before the successful rerun was adding `#print axioms Alloc.resolution`.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/support-list.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/support-list"
USE_MATHLIB_CACHE=1 bash topics/support-list/lean/verify.sh "$out"
cmp topics/support-list/statement.txt "$out/statement.log"
cmp topics/support-list/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Alloc.resolution : Alloc.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52462644419) at [870d8e4b](https://github.com/ProgramComputer/open-math-research/commit/870d8e4b8a5534d5ddd4bcfe35f7a62f7634907d) built all 4 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 34,903,003 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 10,193 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Alloc.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 10,193 declarations with no errors. Lean4Lean accepted the same export and reported 9,370 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52463649286) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52464028446) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit c4685e23](https://github.com/ProgramComputer/open-math-research/commit/c4685e23a503e318833467dbf4c3fbceac954efe).

[Zenodo DOI 10.5281/zenodo.25742414](https://doi.org/10.5281/zenodo.25742414) archives the 4 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `cbb5eb5e403db95884dbb777f90e84b61fe96690bcca35098d5e0b79f72552c7`. Use the pinned tools and commands above at that commit to rebuild the proof.

# Checking the impossibility of a fixed machine threshold

[The original question](https://math.haifa.ac.il/lea/flow.pdf#page=17) asks whether a fixed finite augmentation suffices for competitive ratio one. [`Extra.resolution`](lean/Resolution.lean) proves [`Extra.Claim`](lean/MachineClaim.lean) with a strict gap relative to an explicit serial schedule. Minimizing the serial cost only strengthens the comparison. No optimal schedule existence theorem is needed.

[MachineModel](lean/MachineModel.lean) uses $n=2\thinspace \mathrm{size}(m+1)$ and $\mathrm{size}(0)=1$. Jobs are labeled by pairs of natural numbers. On every legal input a fixed seed respects release dates, uses at most $m$ overlapping half-open intervals and respects the joint history strictly before each release. Only total cost needs to be measurable and integrable. The two public size extremes and job count are fixed before the policy is quantified. The bad input and serial schedule do not depend on the realized seed.

- [Comparison](lean/Comparison.lean) checks the single-machine schedule and both cost bounds. [Prefix](lean/Prefix.lean) establishes agreement across branches.
- [Integral](lean/Integral.lean) bounds the expectation using outer measure, including for nonmeasurable sets of seeds.
- [Overlap](lean/Overlap.lean) passes the occupation of prior jobs to the next window. [Delay](lean/Delay.lean) converts a long wait to a strict cost gap. [Forced](lean/Forced.lean) proves the induction.

The paper also gives a common finite family with rational data, a single distribution against the policies and relaxations for almost-sure conditions. These refinements are outside the Lean claim. The optimal dependence on machine count remains open.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/extra-machines.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/extra-machines"
USE_MATHLIB_CACHE=1 bash topics/extra-machines/lean/verify.sh "$out"
cmp topics/extra-machines/statement.txt "$out/statement.log"
cmp topics/extra-machines/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Extra.resolution : Extra.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52461188052) at [9a186199](https://github.com/ProgramComputer/open-math-research/commit/9a1861997c463d2c2f619ddd70ff0d90d1e75bad) built all 16 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 123,226,849 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 27,670 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Extra.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 27,670 declarations with no errors. Lean4Lean accepted the same export and reported 26,140 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52462209269) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52462618956) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit dcd453f9](https://github.com/ProgramComputer/open-math-research/commit/dcd453f9c8d7680dfb2ebd21ccf23dc6f3c10037).

[Zenodo DOI 10.5281/zenodo.25742027](https://doi.org/10.5281/zenodo.25742027) archives the 16 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `12b59e4bd5bcb6c8eb0de4a2e0b716e2fc85921ef1430a751d05d141ed7516a6`. Use the pinned tools and commands above at that commit to rebuild the proof.

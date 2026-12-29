# Verification of the unweighted Max-3-Cut counterexample

[CutClaim.lean](lean/CutClaim.lean) states the negation of the universal [existence guarantee](https://arxiv.org/pdf/1810.09278v1#page=12) with extra size and connectivity requirements. It specifies three available colors, a finite vertex set, a symmetric loopless relation and payoff equal to the number of differently colored neighbors. Every coloring must have a nonempty coalition with strict gains for all members and unchanged colors off the coalition.

[Resolution.lean](lean/Resolution.lean) proves `CutGame.resolution : CutGame.Claim`. The witness has 1,255 vertices, each at distance at most two from a common vertex. Ambient indices outside the finite set never contribute. Every coloring of that set extends arbitrarily outside it.

* [Deviation](lean/Deviation.lean) relates payoff to conflict counts. [Graph](lean/Graph.lean) supplies all eight parts and the edge predicate. [Bills](lean/Bills.lean) decomposes each cost from these edges.
* [Anchors](lean/Anchors.lean) forces distinct anchor colors. [Pin](lean/Pin.lean) counts the incomplete joins. [Split](lean/Split.lean) excludes split groups with a simultaneous recoloring described in [§6](paper.pdf#page=7).
* [Forced](lean/Forced.lean) determines the last three classes. [The final move](lean/Resolution.lean) proves strict improvement. The universal existence question falls at three colors. The extension to every fixed $k\ge3$ is a separate written result.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/strong-max-cut.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/strong-max-cut"
USE_MATHLIB_CACHE=1 bash topics/strong-max-cut/lean/verify.sh "$out"
cmp topics/strong-max-cut/statement.txt "$out/statement.log"
cmp topics/strong-max-cut/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS CutGame.resolution : CutGame.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52494211834) at [fca488f1](https://github.com/ProgramComputer/open-math-research/commit/fca488f191655ad038d4700410b03c011c8bacff) built all 14 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 6,235,386 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 4,764 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'CutGame.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 4,764 declarations with no errors. Lean4Lean accepted the same export and reported 4,312 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52494881281) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52495242344) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit e7c9562e](https://github.com/ProgramComputer/open-math-research/commit/e7c9562eb7809e4ad9b85014e94c0d4bd80013f7).

[Zenodo DOI 10.5281/zenodo.25748895](https://doi.org/10.5281/zenodo.25748895) archives the 14 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `3fe5d7d760a7379fcec6343a93f54a1f8acbc573886be4a1215bd9a0dda57668`. Use the pinned tools and commands above at that commit to rebuild the proof.

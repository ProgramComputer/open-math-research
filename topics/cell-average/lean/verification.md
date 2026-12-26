# Verification of three cell-average reductions

**26 December 2026. Partial coverage of [Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20).** [CellAverage.reduction](Reduction.lean) proves [CellAverage.OpenReduction](OpenTest.lean). For each degree separately, the proposed rules at $0<u<1$ imply both the equality of the two infima and existence of a common nonzero square minimizer for every $-1\le\theta\le1$. The [intersection and continuation arguments](continuation.md) now provide those rules under explicit hypotheses. No unconditional construction for every degree and weight is claimed.

## What was checked

The [independent specification](OriginalOCAD.lean) was written, compiled and hashed before comparison. Its author proved the [equivalence](CompareOCAD.lean) to the table formulation including all zero-denominator cases. See the [comparison record](statement-review.md). Another agent inspected the original 23 sources and the precise implication against the preprint in the [reduction review](reduction-review.md).

I compiled the [47 pinned files](sources.sha256) with warnings as errors on macOS arm64 using cached dependencies. The local cache combines two sparse trees, one without Git metadata. I could verify the revision in the other tree. The clean Linux job below enforces the pin and checks for changes in each dependency.

| Component | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The [statement export](statement.txt) matched the first 31,038,761 bytes of the proof export. The [closure audit](export.json) found the required type and 10,932 reachable declarations, with no extras. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The printed axiom reports for `OriginalOCAD.claim_iff`, `OriginalOCAD.totalDegreeQuestion_iff` and `CellAverage.reduction` agree. Nanoda reported 10,932 declarations checked with no errors. Lean’s kernel accepted the export, and Lean4Lean reported 10,042 declarations checked. These are the counts reported by the respective tools.

## Extension to intersections and continuation

The [independent agent-assisted review](path-review.md) passed. The proof now describes the sum of absolute coordinate differences used in the local contraction. The 24 additional modules use the same pins and leave the earlier 23 sources unchanged. The [pointwise specification](NodeTest.lean) and [path specification](PathTest.lean) give distinct sufficient hypotheses. Both target `OriginalOCAD.AtDegree` at every weight in the closed interval. Only the path test requires continuous input data. Both require the linear independence test on leading forms. The path test requires strict positivity at the starting nodes and nonvanishing of the integrated determinant at common zeros in the closed square for intermediate parameters. The pointwise test permits zero weights.

| Checked implication | Separate statement prefix in bytes | Reachable declarations and Nanoda count | Lean4Lean count |
|---|---:|---:|---:|
| [CellAverage.via_intersections](Intersections.lean) of type [CellAverage.IntersectionTest](NodeTest.lean) | [32,472,518](intersection-statement.txt) | [11,603](intersection-export.json) | 10,696 |
| [CellAverage.via_path](ContinueRule.lean) of type [CellAverage.PathTest](PathTest.lean) | [32,502,664](path-statement.txt) | [11,768](path-export.json) | 10,857 |

Both prefixes matched byte for byte. Each closed dependency export passed Lean's kernel, Nanoda and Lean4Lean. The closure checks found the stated type, no extra declarations and only `propext`, `Classical.choice` and `Quot.sound`. The printed axiom reports for `Intersection.rule`, `via_intersections`, `local_node`, `NodePath.continues` and `via_path` agree. The linked JSON records include the proof export hashes. The statement checks establish exact type identity. They do not prove the hypotheses or substitute for mathematical review.

## Reproduce the check

Use Bash, Git, Python 3, `sha256sum`, the pinned Lean distribution and a C++ build toolchain for Lake. Allow network access for Mathlib and its dependencies. Start at the repository root. The [Linux workflow](../../../.github/workflows/cell-average-reduction.yml) verifies the Lean archive checksum. The [common environment](../../../shared/lean/release-4.37.1/environment.sh) checks the compiler and dependency revisions.

```sh
(cd topics/cell-average/lean && sha256sum -c sources.sha256)
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/cell-average/lean/verify.sh "$out"
for prefix in '' intersection- path-; do
  cmp "topics/cell-average/lean/${prefix}statement.txt" "$out/${prefix}statement.log"
  cmp "topics/cell-average/lean/${prefix}export.json" "$out/${prefix}summary.json"
done
```

The [driver](verify.sh) exports the specifications before their corresponding proofs. Expect three `PASS` lines for `CellAverage.reduction`, `CellAverage.via_intersections` and `CellAverage.via_path`, each naming Lean, Nanoda and Lean4Lean. The six comparisons should exit silently with status zero on the pinned Linux build.

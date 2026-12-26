# Verification of seven cell-average reductions

**26 December 2026. Partial coverage of [Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20).** [CellAverage.reduction](Reduction.lean) proves [CellAverage.OpenReduction](OpenTest.lean). For each degree separately, the proposed rules at $0<u<1$ imply both the equality of the two infima and existence of a common nonzero square minimizer for every $-1\le\theta\le1$. The [intersection and continuation arguments](continuation.md) now provide those rules under explicit hypotheses. No unconditional construction for every degree and weight is claimed.

## What was checked

The [independent specification](OriginalOCAD.lean) was written, compiled and hashed before comparison. Its author proved the [equivalence](CompareOCAD.lean) to the table formulation including all zero-denominator cases. See the [comparison record](statement-review.md). Another agent inspected the original 23 sources and the precise implication against the preprint in the [reduction review](reduction-review.md).

I compiled the [186 pinned files](sources.sha256) with warnings as errors on macOS arm64 using cached dependencies. The local cache combines two sparse trees, one without Git metadata. I could verify the revision in the other tree. The clean Linux job below enforces the pin and checks for changes in each dependency.

| Component | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The [statement export](statement.txt) matched the first 31,038,761 bytes of the proof export. The [closure audit](export.json) found the required type and 10,932 reachable declarations, with no extras. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The printed axiom reports for `OriginalOCAD.claim_iff`, `OriginalOCAD.totalDegreeQuestion_iff` and `CellAverage.reduction` agree. Nanoda reported 10,932 declarations checked with no errors. Lean’s kernel accepted the export, and Lean4Lean reported 10,042 declarations checked. These are the counts reported by the respective tools.

## Intersections, rank and initial nodes

[The earlier review](path-review.md) covers the [first path proof at 42d0a487](https://github.com/ProgramComputer/open-math-research/tree/42d0a487be8602709e9dddc004ac763dc5686839/topics/cell-average/lean) with a separate leading-rank assumption. That version reported 11,768 declarations for `via_path`. The current [path specification](PathTest.lean) omits the rank field. [NodeWeight](NodeWeight.lean) derives it where needed using [simple_rank](SimpleRank.lean). The [pointwise test](NodeTest.lean) retains the older explicit field. Its statement and proof exports are unchanged.

The [polynomial family test](FamilyTest.lean) replaces the initial list of nodes by conditions on one-dimensional polynomials. It uses exact degree in the first variable. The alternative `via_row_max` establishes the same starting assertion from square positivity. See the [proof](start-rank.md), [independent rank review](rank-review.md) and [independent starting-node review](start-review.md). Both reviews were agent-assisted. The 17 starting sources include `RowAudit.lean`, called `Audit.lean` in the review packet.

## The specified polynomial family

[SpatialTest](SpatialTest.lean) uses the rate restricted to a fixed parity and quantifies over all normalized optimizers there. [BlockPathTest](BlockPathTest.lean) supplies one such optimizer at every $0<u\le1$ and proves uniqueness. The test therefore cannot pass vacuously because the optimizer does not exist. [Spatial](Spatial.lean) constructs every field of [RowFamily](FamilyTest.lean) except the exclusions from these and the auxiliary lemmas. Its only extra input for $k\ge4$ is `Exclusion (k/2)`. See the [proof](spatial.md) and [agent-assisted independent review](spatial-review.md).

## All boundary cases

The [side proofs](../sides/README.md) remove the boundary hypothesis for every degree $k\ge4$. The [vertical theorem](VerticalResult.lean) supplies its own [derivative bound](WaveResult.lean). The [interior reduction](Interior.lean) then combines both [odd](OddSide.lean) and [even](EvenSide.lean) horizontal estimates. In [the separate statement](InteriorTest.lean) the only remaining condition concerns the residual at interior common zeros. The audits include the kernel and scalar formulas, both summation certificates, and the side estimates. Neither the Python certificate checks nor the angular proof are premises.

The [vertical review](../sides/side-review.md) and [horizontal review](../sides/horizontal-review.md) are independent agent-assisted assessments of the mathematics and Lean scope. The local kernel runs were separate from those reviews.

## One obstruction for all total degrees

[CellAverage.via_obstruction](Obstruction.lean) proves [CellAverage.ObstructionTest](ObstructionTest.lean). Failure of the [original total-degree conjecture](OriginalOCAD.lean) would force an interior common zero with vanishing residual at some half degree $n\ge2$ and weight parameter $0<u<1$. The converse is not part of this theorem. The half degrees zero and one require no assumptions. Their [explicit rules](SmallRules.lean) use an empty residual sum or the origin and a reflected endpoint pair. The [independent agent-assisted review](ob-review.md) gives the moment computations and checks the scope against the source. These are supporting cases of the reduction, with no novelty claim for the low degrees.

## Current audit totals

Each row gives the checked theorem, its separate type, the matched statement prefix in bytes and two replay counts. Nanoda counted every declaration reachable from the target, including its type. The last column is the count reported by Lean4Lean.

| Theorem | Specification | Prefix bytes | Nanoda | Lean4Lean |
|---|---|---:|---:|---:|
| [reduction](Reduction.lean) | [OpenReduction](OpenTest.lean) | [31,038,761](statement.txt) | [10,932](export.json) | 10,042 |
| [via_intersections](Intersections.lean) | [IntersectionTest](NodeTest.lean) | [32,472,518](intersection-statement.txt) | [11,603](intersection-export.json) | 10,696 |
| [via_path](ContinueRule.lean) | [PathTest](PathTest.lean) | [30,344,979](path-statement.txt) | [11,861](path-export.json) | 10,943 |
| [simple_rank](SimpleRank.lean) | [RankTest](SimpleData.lean) | [20,209,207](rank-statement.txt) | [10,454](rank-export.json) | 9,608 |
| [via_orthogonality](RowRoots.lean) | [OrthogonalRootTest](RowRootTest.lean) | [29,721,067](roots-statement.txt) | [9,418](roots-export.json) | 8,605 |
| [via_row_start](RowStart.lean) | [RowStartTest](RowStartTest.lean) | [29,755,906](start-statement.txt) | [10,489](start-export.json) | 9,627 |
| [via_row_bridge](RowBridge.lean) | [RowBridgeTest](RowBridgeTest.lean) | [29,755,414](bridge-statement.txt) | [10,501](bridge-export.json) | 9,639 |
| [via_row_max](RowMax.lean) | [RowMaxTest](RowMaxTest.lean) | [29,756,492](max-statement.txt) | [10,513](max-export.json) | 9,651 |
| [via_family](Family.lean) | [FamilyTest](FamilyTest.lean) | [30,333,404](family-statement.txt) | [12,133](family-export.json) | 11,211 |
| [legendre_tilted](Tilted.lean) | [LegendreTest](LegendreData.lean) | [17,961,952](tilted-statement.txt) | [8,247](tilted-export.json) | 7,514 |
| [scaled_test](Scaled.lean) | [ScaledTest](ScaledTest.lean) | [26,955,482](scaled-statement.txt) | [9,999](scaled-export.json) | 9,181 |
| [auxiliary](AuxAnn.lean) | [AuxTest](AuxTest.lean) | [26,976,757](aux-statement.txt) | [8,372](aux-export.json) | 7,637 |
| [via_product_pos](ProductStrict.lean) | [ProductPosTest](BlockTest.lean) | [24,205,993](product-statement.txt) | [9,790](product-export.json) | 8,965 |
| [via_block_path](BlockPath.lean) | [BlockPathTest](BlockPathTest.lean) | [32,647,199](block-statement.txt) | [11,531](block-export.json) | 10,627 |
| [via_spatial](Spatial.lean) | [SpatialTest](SpatialTest.lean) | [33,155,227](spatial-statement.txt) | [12,587](spatial-export.json) | 11,657 |
| [via_q_kernel](QKernel.lean) | [QKernelTest](QKernelTest.lean) | [33,395,443](q-kernel-statement.txt) | [11,610](q-kernel-export.json) | 10,706 |
| [via_q_rate](QRate.lean) | [QRateTest](QRateTest.lean) | [33,366,706](q-rate-statement.txt) | [11,638](q-rate-export.json) | 10,734 |
| [via_sides](Sides.lean) | [SidesTest](SidesTest.lean) | [33,387,111](sides-statement.txt) | [11,661](sides-export.json) | 10,757 |
| [via_sides_bound](SidesBound.lean) | [SidesBoundTest](SidesBoundTest.lean) | [26,949,694](side-bounds-statement.txt) | [8,181](side-bounds-export.json) | 7,454 |
| [via_side_end](SideEnd.lean) | [SideEndTest](SideEndTest.lean) | [26,936,575](side-end-statement.txt) | [8,232](side-end-export.json) | 7,503 |
| [vertical](VerticalResult.lean) | [VerticalTest](VerticalTest.lean) | [32,635,805](vertical-statement.txt) | [12,076](vertical-export.json) | 11,167 |
| [wave_bound](WaveResult.lean) | [WaveBound](WaveBound.lean) | [29,682,552](wave-statement.txt) | [10,744](wave-export.json) | 9,892 |
| [via_v_sum](VSum.lean) | [VSumTest](VSumTest.lean) | [27,696,005](vsum-statement.txt) | [9,239](vsum-export.json) | 8,439 |
| [via_interior](Interior.lean) | [InteriorTest](InteriorTest.lean) | [33,154,781](interior-statement.txt) | [13,117](interior-export.json) | 12,182 |
| [even_side](EvenSide.lean) | [EvenSideTest](EvenSideTest.lean) | [29,691,985](even-side-statement.txt) | [10,108](even-side-export.json) | 9,286 |
| [odd_side](OddSide.lean) | [OddSideTest](OddSideTest.lean) | [29,702,977](odd-side-statement.txt) | [10,995](odd-side-export.json) | 10,140 |
| [via_obstruction](Obstruction.lean) | [ObstructionTest](ObstructionTest.lean) | [33,182,992](obstruction-statement.txt) | [13,137](obstruction-export.json) | 12,202 |

All 27 closures contained precisely the reachable declarations. Each separately exported statement matched the beginning of the proof export byte for byte. Lean, Nanoda and Lean4Lean accepted each export. In every audit the only axioms were `propext`, `Classical.choice` and `Quot.sound`. The printed axiom checks agreed. The local run used fresh project modules, the cached dependencies described above and the driver’s build and audit commands. It discarded intermediate exports after the checks to conserve disk space. The workflow retains those exports. Type identity does not establish nonvanishing at interior common zeros.

## Reproduce the check

Use Bash, Git, Python 3, `sha256sum`, the pinned Lean distribution and a C++ build toolchain for Lake. Allow network access for Mathlib and its dependencies. Start at the repository root. The [Linux workflow](../../../.github/workflows/cell-average-reduction.yml) verifies the Lean archive checksum. The [common environment](../../../shared/lean/release-4.37.1/environment.sh) checks the compiler and dependency revisions.

```sh
(cd topics/cell-average/lean && sha256sum -c sources.sha256)
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/cell-average/lean/verify.sh "$out"
for prefix in '' intersection- path- rank- roots- start- bridge- max- family- tilted- scaled- aux- product- block- spatial- q-kernel- q-rate- sides- side-bounds- side-end- vertical- wave- vsum- interior- even-side- odd-side- obstruction-; do
  cmp "topics/cell-average/lean/${prefix}statement.txt" "$out/${prefix}statement.log"
  cmp "topics/cell-average/lean/${prefix}export.json" "$out/${prefix}summary.json"
done
```

The [driver](verify.sh) exports the specifications before their corresponding proofs. Expect 27 `PASS` lines, each naming Lean, Nanoda and Lean4Lean. All 54 comparisons should exit silently with status zero on the pinned Linux build.

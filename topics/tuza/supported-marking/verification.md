# Verification of the marking theorem

The [separate statement](lean/MarkingStatement.lean) fixes any maximum packing of triangles in a finite simple graph without a four-clique. Its packed edges are the union of the unordered pairs of distinct vertices in the packed triangles. A page is an actual triangle whose intersection with that union consists of exactly one edge, on its owner. Two pages count separately only if their vertex sets differ.

[TuzaMarking.marking](lean/MarkingCover.lean) proves `TuzaMarking.Intended`. The cover consists of graph edges from the specified packing and meets every triple of pairwise adjacent vertices. The theorem adds the savings to the left side so that the inequality is exact in the natural numbers. The corollary `TuzaMarking.supported_cover` gives the subtraction form and both threshold conclusions. For $k$ owners, $a$ with pages and $r$ with at least two pages, the cover has size at most $3k-a-r$. This gives at most $2k$ when $a+r\ge k$ and strictly less when $a+r>k$.

## Proof map

* [Exchange](lean/MarkingExchange.lean) chooses one allowed replacement per touched owner outside the removed set. This counts an owner only once even if it supplies two connectors.
* [Pages](lean/MarkingPages.lean) proves that all pages of one owner have the same base. It also identifies collisions at a shared vertex.
* [Residual triangles](lean/MarkingResidual.lean) forces a collision for every restriction of page choices that leaves at least one page per touched owner. The argument works in the original graph. Every triangle missing the selected edges of inactive owners meets only active owners.
* [Marking rule](lean/MarkingRule.lean) fixes one page and varies the other. The only possible common head stays fixed, so each owner of an incoming leg at that head has exactly one page.
* [Two marks](lean/MarkingDouble.lean) would give an exchange that increases the packing. This includes red connectors and coincident owners of two blue connectors.
* [Cover](lean/MarkingCover.lean) bounds each owner's contribution, sums it and proves coverage.

## Clean build and kernel replay

Use Bash, Git, Python 3.10 or later, a C toolchain, `sha256sum`, a network connection for dependencies and [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) on PATH. The shared environment checks the Lean commit, [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and all package revisions in the [manifest](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json).

1. From the repository root choose a new directory for the outputs.

```sh
work=$(mktemp -d)
```

2. Run the [build and audit](lean/check.sh). Set `MATHLIB_SRC` to an absolute path to reuse a clean pinned checkout. To request the mathlib cache set `USE_MATHLIB_CACHE=1`.

```sh
bash topics/tuza/supported-marking/lean/check.sh "$work/check"
```

3. Expect 14 axiom reports, the [pinned export summary](export.json), then `PASS SupportedCover.verified, both statements and both kernels`. Inspect `toolchain.txt`, `MarkingAudit.log`, `Comparison.log`, `report.json`, `official.log` and `nanoda.log` under `$work/check`.

## Proof archive

[Zenodo version DOI 10.5281/zenodo.25601260](https://doi.org/10.5281/zenodo.25601260) contains the ten Lean source files at [verified commit 8265984909e1](https://github.com/ProgramComputer/open-math-research/tree/8265984909e13d2cd1fddbe38e0c2c0dae447726/topics/tuza/supported-marking). We downloaded the public archive and matched each file to the checked sources byte for byte. The SHA-256 of the ZIP is `61746285aba7fc8f68175b98101b93e58f6a4302b39a59b78686ec8952afa539`. The [publication replay on Linux](https://github.com/ProgramComputer/open-math-research/actions/runs/51585136181) reproduced the local export digest.

## What the export checks

[Specification.lean](lean/Specification.lean) imports only mathlib. It defines packing, support, page and the two counts separately from the development. The [comparison](lean/Comparison.lean) applies the proven corollary directly to this second specification.

The script extracts the proof with `leanexport Comparison -- SupportedCover.verified`. The [export checker](../../../shared/lean/release-4.37.1/check.py) verifies that the exported theorem has the literal type `SupportedCover.Claim` and that its definition occurs in the dependency closure. All 6,087 declarations are reachable. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. Both `leanchecker --from-export proof.ndjson` and the independently implemented Rust kernel Nanoda (`8de7e0c4ed3052745a7f8725164efd9e76d84c56`) bundled with Lean accepted the proof. The script compares the full export hash and metadata with the recorded report.

## Checks on 24 December 2026

The local arm64 macOS build used Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`) and compiled imports from mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The mathlib and eight package revisions matched and their tracked files were clean. We compiled seven proof modules and two comparison modules with `lean -DwarningAsError=true -o NAME.olean NAME.lean` in the order in the script. The seven proof modules were checked with `MarkingAudit.lean`. All 13 development reports and the comparison report passed. To limit disk use we streamed the export separately to the metadata checker and each kernel, using `/dev/stdin` for the file arguments. Lean printed `Lean default kernel accepts the solution` and Nanoda reported `Checked 6087 declarations with no errors`.

The [blind reviewer](review.md) checked the written proof and the meaning of the Lean statements. See the [source comparison](sources.md) for earlier results. This is full verification of the supported estimate for four-clique-free graphs. The unrestricted conjecture remains open.

The [clean Linux build of the reviewed revision](https://github.com/ProgramComputer/open-math-research/actions/runs/51584702963/job/159435108793) in [research PR 660](https://github.com/ProgramComputer/open-math-research/pull/660) verified all 14 reports and both kernel checks. Its single exported file matched the macOS digest `73ea9ba4d799fb810fcb26908e0c9f50feeab7795793cac916676cf6b38a1ed1`.

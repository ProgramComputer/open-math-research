# Verification of the negative answer to question R

## Checked source archive

[Zenodo version 10.5281/zenodo.25593160](https://doi.org/10.5281/zenodo.25593160) contains `RainbowQuestion.lean`, `Squares.lean` and `CoverBound.lean` from [main commit 443e245](https://github.com/ProgramComputer/open-math-research/commit/443e245cef235f99afe2a2305ace7c8e7a859f8c). No other repository proof modules are imported. The [research replay](https://github.com/ProgramComputer/open-math-research/actions/runs/51538888199/job/159282706972) and [publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/51539376707/job/159284316623) both produced the same 39,346,264-byte proof export as the local build. The exported statement comparison and audit JSON also matched byte for byte.

I downloaded the public ZIP and compared its complete file list and bytes with the reviewed sources. Its SHA-256 is `fb45445e4e9b1eb6de20aeb0489f89d2198af068939e63e05b8e8c75bcbc5cd9`. To reproduce from the archive, check out the linked commit, extract the three files over the corresponding files under `topics/tuza/rainbow-bound/lean/` and run the build command below.

## Statement

[AI Math Experiments, 1 November 2026, Section 6](https://github.com/pappa211/ai-math-experiments/blob/e93e3c8b5a04b561190d02dd4c6092bc0903b1bf/papers/tuza-further-investigations/main.md#L520-L528) permits disconnected graphs and zero weights. The cover can select vertices only. The question is equivalent to the existence of a cover and a rainbow matching with the stated size comparison. One direction uses extremal witnesses, which exist by finiteness. In the other direction a minimum cover can only be smaller and a maximum rainbow matching can only be larger.

The separately written [specification](lean/RainbowQuestion.lean) defines `Rainbow.R` on finite sets of vertices and edges. Natural-number names suffice for the vertices and used colors by relabeling. Each edge is a triple of increasing endpoints and color. The simplicity condition forbids multiple triples on an endpoint pair. Any triangle has an increasing ordering of its vertices, precisely what `TriangleFree` excludes. The weights are real. Unused colors have sum zero. The negation is `Rainbow.Disproof`.

The [instance module](lean/Squares.lean) checks simplicity, triangle-freeness, proper coloring and feasibility. It verifies the integer loads in half units and proves the real sum formula by induction. A rainbow matching injects into five slots because each square contributes at most one edge and joining edges share their color with the isolated edge. The [cover proof](lean/CoverBound.lean) checks the twelve cover conditions on eight membership bits and applies the bound to both blocks. A disjoint final edge costs one more vertex. The kernel evaluates finite decisions directly. No native decision oracle is used.

## Rebuild and replay, 24 December 2026

The [script](lean/verify.sh) uses the [shared release environment](../../../shared/lean/release-4.37.1/environment.sh) and [export auditor](../../../shared/lean/release-4.37.1/check.py). Use the prerequisites in the [README](README.md). An existing clean dependency checkout can be supplied with `MATHLIB_SRC`. The script verifies its Git revision and those of its dependencies.

```sh
bash topics/tuza/rainbow-bound/lean/verify.sh /tmp/rainbow-check
```

The local build used macOS arm64, Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The import build completed 1,846 jobs. A clean proof directory rebuilt the three modules with warnings as errors. The [hosted workflow](../../../.github/workflows/tuza-rainbow.yml) pins the Linux release and repeats the checks.

| Check | Observed local result |
| --- | --- |
| `#print axioms Rainbow.disproof` | `propext`, `Classical.choice`, `Quot.sound` |
| `leanexport RainbowQuestion -- Rainbow.Disproof` | [Statement export](statement-macos.txt) matched the first 30,331,601 bytes of the proof export exactly |
| `leanexport CoverBound -- Rainbow.disproof` | Exporter and format 3.1.0. [Audit](audit-macos.json) found 9,251 declarations reachable out of 9,251 and the exact type `Rainbow.disproof : Rainbow.Disproof` |
| `leanchecker --from-export solution.ndjson` | Lean default kernel accepted |
| `nanoda_bin` with [configuration](../../../shared/lean/release-4.37.1/nanoda.json) | Bundled Nanoda at `8de7e0c4ed3052745a7f8725164efd9e76d84c56` checked 9,251 declarations with no errors |
| `lean4lean --import solution.ndjson` | Bundled Lean4Lean from the same Lean release checked 8,490 declarations |

The independent kernels report their own declaration counts. The byte comparison is internal to each build. The local digests document this run. The final `PASS` requires all replay steps to succeed.

## Independent checks and scope

A [fresh agent-assisted blind reviewer](blind-review.md) reconstructed the graph independently, read the anonymous paper, tested the extrema and rebuilt the three modules. No substantive objection remained. The manuscript distinguishes the joining rule from Kelk and Stamoulis’ earlier bipartite ring. Page breaks separate the question, counterexample and scope. The [separate Python check](example.py) branches on endpoints of an uncovered edge and on inclusion or omission of a matching edge. It returned 11 and 5.

The Lean result covers all of the disproof of R. The exact attaining sets, the positive-weight family and failure of the path closure rule in this witness are additional written observations. No formal or mathematical resolution of the unrestricted Tuza conjecture follows.

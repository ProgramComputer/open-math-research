# Verification of the three-common-neighbor bound

ProgramComputer with Codex developed the proof. Two separate agent-assisted reviewers checked the product of the three complete center neighborhoods and the final packing and cover in every remaining case, respectively. The hypotheses are a finite simple edge-minimal counterexample, maximum degree at most eleven and at most five triangles per edge. The conclusion bounds the number of common neighbors of each triangle by three. **Lean or Rocq coverage is ⬜ None.** [Proof](proof.md) · [Independent product review](product-review/README.md) · [Independent residual review](literals/README.md)

## Reproduction

Run both checks from this topic directory. They require Python 3.10 or newer and a C++20 compiler named `c++`. The first command accepts an alternative compiler via `--cxx` and uses up to 120 MiB of temporary disk space. The first check uses nine compressed text tables. The second uses the two residual membership lists, their canonical tables and the explicit packing and cover trees. [Hosted replay workflow](../../../../.github/workflows/tuza-three-common-neighbors.yml)

```sh
python3 -B product-review/compact.py .
python3 -B literals/check.py
```

The product reviewer reconstructed 862,060 raw encodings in 31,033 orbits and independently computed 71,500,032 local costs. The replay checks all 3,904 core choices, regenerates the two partitions and compares every entry and multiplicity in the residual lists. The construction of the distributions, allowable symmetries and exterior cover cost is recorded with the checker. [Product replay output](product-review/minimal-replay.txt)

| Domain | Product nodes | Residual boxes | Raw product occurrences | Canonical triples | Branch decisions | Packing and cover leaves | Book contradictions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Every tip has at most seven private contacts | 31,767 | 266 | 44,064 | 36 | 142 | 328 | 2 |
| One tip has eight private contacts | 44,637 | 54 | 1,090 | 45 | 65 | 144 | 0 |

The residual reviewer regenerated the keys from the raw boxes and checked a disjoint partition by the first present edge at each of 207 branch decisions. At all 472 packing and cover leaves, the selected edges cover every triangle meeting the packing, even after allowing exterior vertices and optional cross edges. Each leaf spends at most two edges per packed triangle. The remaining two leaves force a sixth triangle on an edge. [Explicit certificates](literals/certificates.json) · [Literal replay output](literals/replay.txt)

The installed-package commands passed with Python 3.13.5 and Apple Clang 21.0.0. GitHub’s Markdown preview was checked for all 58 formulas across the proof and the two reviewer reports.

## Source comparison

Zsolt Tuza’s *A conjecture on triangles of graphs*, Graphs and Combinatorics **6** (1990), 373–380, states the general packing–covering conjecture. The present theorem excludes a local configuration in the bounded-degree and bounded-book case. The earlier topic screen records the published statement, the 1984 source cited there and the scope of the bounded-degree literature. [Version of record](https://doi.org/10.1007/BF01787705) · [Eligibility and earlier searches](../../eligibility.md)

On 2026-12-12, searches for “Tuza triangle packing covering four-cliques common neighbors triangle maximum degree 11 book five” and variants using “reducible configuration” included indexed GitHub and X pages. The GitHub repository search used “Tuza triangle packing covering”. These searches returned no external proof of this local statement. X search coverage is limited to accessible, indexed material. Kandasamy reports the degree-ten bound. Vuong reports a factor of eight thirds for general graphs. [Kandasamy, Theorem 1.1](https://arxiv.org/abs/2610.15269) · [Vuong, version 1](https://arxiv.org/abs/2612.12882v1)

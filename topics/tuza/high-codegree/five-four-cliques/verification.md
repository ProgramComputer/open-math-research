# Verification of the five-four-clique bound

**Formal status.** ⬜ None. The two finite lemmas use exact integer matching, integral costs and exhaustive finite graph enumeration.

From this directory, run the following with Python 3.10 or later and a C++20 compiler named `c++`.

```sh
python3 -B check.py --save-catalogue /tmp/tuza-five-pairs.json
```

This regenerates the predecessor catalogue, checks its literal reductions, reconstructs the seven families used at the first stage, and checks the complete second-stage domain with temporary compiled programs. The command accepts `--survivors /tmp/tuza-five-pairs.json` for a repeat using the regenerated input.

| Check | Exact scope |
|---|---|
| First-stage endpoint catalogue | 100,119 original rows, 16,085 residual rows after prior reductions |
| Pages in the two-vertex part | 31,341 rooted decisions over seven signatures, 15,899 further pairs excluded |
| Pages in the three-vertex part | 186 residual pairs and 544 qualifying pages, with at least two per pair |
| Four optional edges at each page | 8,704 assignments, 28 book violations, 8,676 retained |
| Cover and packing transfer | 8,116 distinct configurations of core and endpoint wings, 208,944 candidate pivot encodings before the anchor-degree filter |

The first-stage reviewer independently reconstructed the input and all 31,341 decisions. Its results agree with the exploratory implementation in each family. The 544 labeled incidences were also compared directly between the two stages. For the second-stage review, a separate agent rebuilt the core in the original graph labels and chose one saturated page for each of the 186 pairs. For all 2,948 admissible crosses at those pages it checked 9,431 explicit core packings and selections. Its independent wing-cost recurrence and compact third-neighbor census verified the supplied literals in every case. Both reviews were agent-assisted. [Independent second-stage review](review/README.md) · [Literal-certificate replay](review/replay.txt). [First-stage review and sources](first-stage/README.md) · [Second-stage geometry](second-stage/geometry.py) · [Core minimization](second-stage/core.cpp) · [Third-neighborhood enumeration](second-stage/pivots.cpp)

To replay the second-stage review from this directory after generating the catalogue, run

```sh
python3 -B review/verify.py --survivors /tmp/tuza-five-pairs.json --remaining first-stage/remaining.json
```

Linux CI initially stopped at compilation because the core checker relied on an indirect declaration of `std::uint64_t`. The core and independent replay now include the standard `<cstdint>` header explicitly.

## Literature check

On December 12, 2026, we searched the mathematical literature and public web index for “Tuza triangle packing covering minimal counterexample maximum degree eleven book five edge six copies of K4” and related common-neighborhood formulations. GitHub repository search for “Tuza triangle packing maximum degree” and code search for `"four-cliques" "Tuza"` returned no matches. An indexed X search for the degree, book and four-clique terms returned no relevant result. Direct X search was inaccessible. The same-day DOI request could not retrieve the original paper, whose statement had previously been checked in the project’s source screen. These searches did not locate an independent proof of the present structural claim. Vuong’s December 8 preprint proves a general factor of $8/3$. The full factor-two conjecture is still the target of issue 343. [Primary citation and original screen](../../eligibility.md) · [Vuong, arXiv v1](https://arxiv.org/abs/2612.12882v1) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

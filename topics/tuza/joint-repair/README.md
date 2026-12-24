# One set of edges for two repairs in a triangle cover

**Reviewed partial theorem toward [Tuza’s conjecture](https://link.springer.com/article/10.1007/BF01787705#Abs1).** For every finite simple graph $G$, let $\nu(G)$ be the maximum number of pairwise edge-disjoint triangles and $\tau(G)$ the minimum number of edges meeting all triangles. We give a two-stage cover for a fixed optimal configuration. The resulting numerical estimate is

$$
1273\tau(G)\le3378\nu(G).
$$

**Formal verification — 🟩 Full · Lean 4.37.1.** The [checked theorem](lean/VerifiedRepair.lean) gives [both sets and their separate budgets](lean/StageStatement.lean) and the [uniform inequality from vertex triples](lean/TriangleStatement.lean). Tuza’s factor two remains open.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25597989.svg)](https://doi.org/10.5281/zenodo.25597989)

[Joint repair, Theorem 2, pp. 2–6](paper.pdf#page=2) · [Numerical consequence, Theorem 1, pp. 1 and 6](paper.pdf#page=1) · [LaTeX](paper.tex) · [Reproduce the verification](verification.md) · [Independent review](review.md) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

## What the repair does

Fix the first two packings of [Vuong’s configuration](https://arxiv.org/pdf/2612.12882v1#page=2) and maximize the [face score of AaKanrui](https://github.com/AaKanrui/math/blob/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza/TuzaLean/ScoreOptimal.lean) among optimal completions. We extend the [coordinated switches](../uniform-bound/README.md) to private links. The other links each cost one red edge. We can then remove two red edges at each light position and replace them with at most one edge. Any triangle still uncovered uses a nonlink base, so the matching argument applies without a second purchase of the link bases.

## Comparison with earlier work

[The working paper shared by Ruilin Shi on 12 December 2026](https://github.com/shiruilin2026/tuza-conjecture/tree/1a37944d654785dbfb68e5c51976d264e706f6dd) reports the stronger coefficient $3462/1411$. Its full argument is pending independent review. An [independent check of the early inequalities](comparison/shi-short-review.md) supports the already stronger coefficient $13/5$. Our formal proof concerns a different construction and does not depend on either estimate. See the [source and scope record](sources.md).

## Build the paper

With Python 3.10 or later, Tectonic 0.17.0, its standard bundle, curl and network access, run this from the repository root.

```sh
python3 shared/manuscripts/check.py --build --links topics/tuza/joint-repair/paper.tex
```

Expect a PASS line for the paper. This checks the reviewed files, citation targets and byte-identical PDF output.

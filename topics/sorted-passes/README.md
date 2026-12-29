# When every sorted pass opens new bins

🟩 **Full · Lean 4.37.1** for the counterexample with nine distinct items and twelve copies.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25743919.svg)](https://doi.org/10.5281/zenodo.25743919)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

[Baghel and Segal-Halevi, §4.2, p. 8](https://arxiv.org/pdf/2311.16742v1#page=8) and [Baghel, Ravsky and Segal-Halevi, §5.2, p. 492](https://www.cwi.nl/documents/199841/proceedings.pdf#page=498) proposed $9\mathrm{FFD}_k\le11\mathrm{OPT}+6$ for repeated sorted lists. See the [version of record](https://doi.org/10.1007/978-3-031-71033-9_27) and the [2026 paper, p. 15](https://arxiv.org/pdf/2605.12812v1#page=15).

At capacity 12, take two items of size six and seven of size one. Each sorted pass fills a bin with the halves and opens a bin with the seven units. That second bin has no room for a half and already holds every unit identity. After twelve passes First Fit Decreasing uses 24 bins against an optimum of 19. The proposed inequality would give $216\le215$.

[Theorem 1](paper.pdf#page=1) gives both counts for any number of passes in a two-parameter family. It yields counterexamples for $k=9$ and every $k\ge11$. That family and the general tie argument are on paper. The sharp ratio for each fixed $k$ is outside the claim.

## Reproduce

1. In this directory with Python 3.10 or later, run `python3 independent.py`. Expect the strict inequality, all 10,080 tie orders at the witness and 992 cyclic packing checks.
2. Follow the [Linux build and kernel checks](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Decreasing.resolution : Decreasing.Claim`.
3. From the repository root with Python 3 and Tectonic run `python3 shared/manuscripts/check.py --build --links topics/sorted-passes/paper.tex`. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #930](https://github.com/ProgramComputer/open-math-research/issues/930).

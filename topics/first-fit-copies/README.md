# First Fit on repeated lists can use 17 bins for every 12 optimal bins

🟩 **Full · Lean 4.37.1** for the disproof at two copies and 30 distinct items.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25743699.svg)](https://doi.org/10.5281/zenodo.25743699)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

[Baghel and Segal-Halevi, §4.1, p. 8](https://arxiv.org/pdf/2311.16742v1#page=8) and [Baghel, Ravsky and Segal-Halevi, §5.1, p. 491](https://www.cwi.nl/documents/199841/proceedings.pdf#page=497) proposed $11/8$ as the absolute First Fit ratio when a list repeats. See the [published paper](https://doi.org/10.1007/978-3-031-71033-9_27) and [2026 restatement](https://arxiv.org/pdf/2605.12812v1#page=15).

At capacity 83, take $6r$ distinct items of each size $12,28,41,42,43$ in that order. Process the list twice. Identical items in different passes must occupy different bins. [Theorem 1](paper.pdf#page=2) gives $34r$ bins against an optimum of $24r$ for every positive integer $r$. The case $r=1$ refutes the conjecture. The general family is proved on paper. The sharp ratio for two copies remains open in this work.

## Reproduce

1. With Python 3.10 or later run `python3 verify.py` and `python3 independent.py` here. Expect counts of 34 and 24 at $r=1$ and a pass through $r=12$ in the independent check.
2. Follow the [Linux and kernel instructions](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Repeated.resolution : Repeated.Claim`.
3. From the repository root with Python 3 and Tectonic run `python3 shared/manuscripts/check.py --build --links topics/first-fit-copies/paper.tex`. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #927](https://github.com/ProgramComputer/open-math-research/issues/927).

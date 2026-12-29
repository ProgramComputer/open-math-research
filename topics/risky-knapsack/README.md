# A sharp LP bound for risky stochastic knapsack

🟩 **Full · Lean 4.37.1** for the conjectured upper bound and its improvement to $1+1/e$.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25744278.svg)](https://doi.org/10.5281/zenodo.25744278)

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

In [Barak and Talgam-Cohen, §4, Remark 2, p. 11](https://arxiv.org/pdf/2602.24042v2#page=14), an adaptive policy inserts items of independent random sizes into a unit knapsack. Overflow forfeits all value. Write $\Phi(1)$ for fractional knapsack with the authors' effective values and mean truncated sizes. They asked whether the adaptive optimum is at most $3\Phi(1)/2$.

[Theorem 1](paper.pdf#page=1) gives the sharp coefficient $1+1/e$. The key is to charge only the items retained on successful runs. A potential bounds the fractional cost of those items in expectation. Lean proves the upper bound for adaptive decision trees with arbitrary size laws. The sharpness construction, the correction to the identical-item calculation and the nonadaptive consequence are proved on paper. The exact adaptivity gap remains open in this work.

## Reproduce

1. With Python 3.9 or later, run `python3 verify.py` in this folder. Expect 31 sharpness examples and 1,612 identical-item optima.
2. Follow the [Linux build and replay instructions](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Risky.resolution : Risky.Claim`.
3. From the repository root with Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/risky-knapsack/paper.tex`. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #931](https://github.com/ProgramComputer/open-math-research/issues/931).

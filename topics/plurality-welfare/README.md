# Expected welfare guarantees for voting without a prior

🟩 **Full · Lean 4.37.1** for the deterministic finite improvement, uniform obstruction and strict separation at nine voters.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25745202.svg)](https://doi.org/10.5281/zenodo.25745202)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean statement](lean/VoteClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

[Gonczarowski, Kehne, Procaccia, Schiffer and Zhang](https://doi.org/10.52202/075280-0103) asked whether any rule can improve on plurality's expected welfare guarantee in [NeurIPS 2023, §6.3, p. 10](https://proceedings.nips.cc/paper_files/paper/2023/file/06cb881ec90a657a8f949a62f1b4ee5f-Paper-Conference.pdf#page=10). Each voter assigns independent draws from a common unknown law to a fixed ranking in decreasing order. The benchmark chooses the alternative with the highest expected welfare knowing the law.

Let $k$ be the smaller of the numbers of voters and alternatives, with $k\ge2$.

* **At each fixed size**, every plurality winner strictly improves on the stated guarantee $1/k$.
* **Uniformly over sizes with that minimum**, no deterministic rule improves on $1/k$. See [Theorem 1](paper.pdf#page=2).
* **Can a different rule beat plurality itself?** Yes. For nine voters and three alternatives the best deterministic guarantee is $3/4$. Plurality fails to achieve it, regardless of tie breaking. See [Theorem 5](paper.pdf#page=4).

The [written lottery result](paper.pdf#page=5) gives a sharp asymptotic guarantee of $1/\log k$ for randomized rules. The additional size estimates and the lottery result are outside Lean. The [formal scope](verification.md) explains how the Lean model defines expectation by threshold sums.

## Reproduce

1. With Python 3.10 or later, run `python3 check.py` here. Expect 2,002 anonymous profiles and the ratio $67/93$. Run `python3 quadratic.py` for a separate check of 3,114 quadratic comparisons.
2. Follow the [Linux build and replay instructions](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Vote.resolution : Vote.Claim`.
3. With Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/plurality-welfare/paper.tex` from the repository root. Expect the clean build and link checks to pass. The [arXiv version, PDF p. 11](https://arxiv.org/pdf/2306.15657v2#page=11) also states the conjecture.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #947](https://github.com/ProgramComputer/open-math-research/issues/947).

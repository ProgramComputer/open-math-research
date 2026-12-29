# One secretary query against an offline adversary

🟩 **Full · Lean 4.37.1** for the uniform improvement over $1/e$.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25746061.svg)](https://doi.org/10.5281/zenodo.25746061)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Written proof](proof.md) · [Lean statement](lean/QueryClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Soto and Valdevenito conjectured in [§2.5.2, p. 12](https://arxiv.org/pdf/2609.19016v1#page=12) that $1/e$ is the optimal success probability in SBOffAO1. An adversary fixes the order of all candidates before the algorithm draws a sample. The sample is unavailable for selection. The rest arrive in the induced order. A query gives the number of unseen candidates better than everyone seen so far.

**[Theorem 1](paper.pdf#page=2).** For every $n\ge1$ and every fixed order, an ordinal algorithm using at most one immediate query selects the best candidate with probability at least

$$
\frac{9197}{25000}=0.36788>\frac1e.
$$

An arrival below the sample maximum cannot win, yet its position can guide the choice among better candidates. The [algorithm](paper.pdf#page=3) uses that observation when there are six such candidates. When there are eight it takes a second chance after a nonrecord. The [proof](paper.pdf#page=4) pairs the two outcomes under the same order. This disproves the equality and leaves the exact optimum open.

## Reproduce

1. In this directory, run `python3 verify.py` with Python 3.9 or later and assertions enabled. Expect 40,320 orders and minimum paired gain $1/4332$.
2. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Query.resolution : Query.Claim`.
3. From the repository root, with Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/secretary-query/paper.tex`. Expect a matching PDF and successful citation checks.

ProgramComputer used OpenAI Codex for discovery, formalization, writing and independent agent-assisted review. [Tracking issue #954](https://github.com/ProgramComputer/open-math-research/issues/954).

# The Gaussian KG-index can abandon an improving arm

🟩 **Full · Lean 4.37.1** for a disproof of [Edwards, Fearnhead and Glazebrook, Conjecture 18, printed page 21](https://arxiv.org/pdf/1607.05970v2#page=22).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25737552.svg)](https://doi.org/10.5281/zenodo.25737552)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/KGResolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Approximating both arms' Gittins indices from below can overstate the advantage of exploring the less certain arm. The KG-index policy (KGI) can choose that arm when both the optimal and the greedy policies prefer the other. It can then switch away even though the arm's true Gittins index has increased.

Take independent Gaussian priors with precisions $1,2$, means $0,2388/125$ and unit observation variance. For a standard normal $Z$ use the discount

$$
\gamma=\frac{64}{64+\mathbb E[(Z-64)^+]} .
$$

The first observation $Y$ can fall strictly between $4768/125$ and $4776/125$. Throughout this interval KGI abandons arm one while its Gittins index is rising. This discount is extremely close to one. The example settles the universal claim and gives no estimate of how often the problem occurs in practice.

The formal theorem proves a strict initial reversal and a switch with positive probability. The specific observation interval and the extension to a range of discounts in Theorem 1 are proved in the manuscript. The question appears in both [v1](https://arxiv.org/pdf/1607.05970v1#page=22) and [v2](https://arxiv.org/pdf/1607.05970v2#page=22) of the [journal article](https://doi.org/10.1017/S0269964816000279). The numbering here follows v2.

## Reproduction

With Python 3, Tectonic and its TeX bundle, run the following at the repository root. The checker should report a clean build and a matching PDF.

~~~sh
python3 -B shared/manuscripts/check.py --build --links topics/gaussian-kg/paper.tex
~~~

For the formal disproof, follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). [Issue #846](https://github.com/ProgramComputer/open-math-research/issues/846) records the source search. The argument uses the switching observation of Edwards, Fearnhead and Glazebrook and [Russo’s comparison methods](https://djrusso.github.io/docs/gittins.pdf#page=4). ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

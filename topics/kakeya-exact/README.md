# No exact Hausdorff gauge for the class of planar Kakeya sets

**Theorem.** No dimension function gives positive Hausdorff measure to every compact planar set containing a unit segment in every direction and finite measure to at least one such set. This answers the class question in [Molter and Rela, section 1, pp. 673–674](https://doi.org/10.1016/j.aim.2009.08.019) ([statement on manuscript p. 2](https://arxiv.org/pdf/0904.2710v2#page=2)) and [Rela, section 2.2, p. 9](https://arxiv.org/pdf/1305.3752#page=9).

**Formal verification** · 🟩 Full · Lean 4.37.1. See the [standalone statement](lean/ExactQuestion.lean), [original theorems](lean/ExactResolution.lean), [countable-cover corollary](lean/ExactSigma.lean) and [verification record](verification.md).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25432421.svg)](https://doi.org/10.5281/zenodo.25432421)

Take any nondecreasing right-continuous $h:[0,\infty)\to[0,\infty)$ with $h(0)=0$. For $D_j=3^j$ put

$$
w_j=\sup_{2^{-9D_j}\le d\le 2^{-3D_j}}\frac{D_jd^2}{D_jd^2+h(d)}.
$$

- If $\sum_{j\ge0}w_j$ converges, **every** compact planar Kakeya set has infinite $\mathcal H^h$ measure. In fact, [Corollary 1](proof.md#a-consequence-for-countable-covers) rules out even a countable cover by sets of finite $\mathcal H^h$ measure.
- If the series diverges, **some** compact planar Kakeya set has zero $\mathcal H^h$ measure. The example can depend on $h$.

The same weights measure the cost of covering sampled segments and determine how to distribute pieces of a compact example. This gives a criterion even for gauges with jumps. It allows individual sets with finite positive measure in the second case. It gives no new Fourier restriction, Bochner–Riesz or local smoothing estimate.

- [Proof](proof.md) and [manuscript](paper.tex)
- [Sources, priority search and comparison with the earlier fixed-gauge result](literature.md)
- [Independent reconstruction](independent.md) and [fresh blind review](blind.md), both agent-assisted
- [Independent check of the corollary](sigma-review.md) and [updated reader report](manuscript-review.md)
- [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/575)

ProgramComputer, with assistance from OpenAI Codex.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/kakeya-exact/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

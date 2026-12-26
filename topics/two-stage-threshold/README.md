# Sharp two-stage thresholds at every odd order

**Disproof and replacement theorem.** Let $A_p$ be the best two-stage monotonicity threshold for explicit general linear methods on linear autonomous equations. Let $B_d$ be the optimal strong stability preserving coefficient for implicit linear multistep methods. Both allow any finite history, constant steps and no downwinding.

For every odd $p\ge 1$, $A_p=B_{p+1}>0$ with finite attainment. For every odd $p\ge3$,

$$
A_p=B_{p+1}<B_{p-1}.
$$

[Ketcheson’s Conjecture 4.5.2](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70) compares $A_p$ with $B_{p-1}$. The [author’s 2012 note](https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4) makes the index explicit. The replacement uses one higher implicit order. The proof turns an exponential quadrature on integer lags into both optimal formulas. It gives no runtime comparison or nonlinear order guarantee.

**Formal verification** 🟩 Full · Lean 4.37.1 for Theorem 1. [Statement](lean/GQuestion.lean) · [Proof](lean/GComparison.lean) · [Rebuild and replay](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25646014.svg)](https://doi.org/10.5281/zenodo.25646014)

## Read and reproduce

- [Manuscript PDF](paper.pdf) and [LaTeX source](paper.tex). The paper also proves uniqueness and equality of the least optimizing histories. These refinements and the worked third-order example are outside the formal claim. The general formula for that history is a separate question.
- [Source and prior work](literature.md) · [Independent mathematical review](independent.md) · [Blind review and exposition](blind-review.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/704)
- [Companion result on eventual stabilization](../odd-threshold/README.md). Its polynomial definitions and conversion to the order equations are reused here.

With Python 3.10 or later, Git and Tectonic 0.17.0, run from the repository root.

```sh
python3 shared/manuscripts/check.py --build topics/two-stage-threshold/paper.tex
```

Expect `PASS` for this article. The [verification record](verification.md) gives separate commands for the formal proof.

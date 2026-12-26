# A lower bound on the history of optimal two-stage methods

**Disproof of the square prediction.** How far back must a two-stage time integrator look to attain its best monotonicity threshold? For explicit general linear methods at odd order $p=2m-1$ on linear autonomous equations, [Ketcheson’s 2012 note](https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4) predicts a least history of $m^2$ steps. [Theorem 1](paper.pdf#page=1) proves

$$
k_0(2,2m-1)>\frac{25}{24}m^2\qquad(m\ge256).
$$

**Formal verification** 🟩 Full · Lean 4.37.1 for Theorem 1 and the disproof. [Statement](lean/SQuestion.lean) · [Proof](lean/SResolution.lean) · [Rebuild and replay](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25646621.svg)](https://doi.org/10.5281/zenodo.25646621)

At every maximizing history $k$, the order equations give an integration rule whose nodes lie between $r$ and $kr$, where $r$ is the best radius. Two explicit polynomial tests force these endpoints far enough apart to rule out the proposed cutoff.

The theorem excludes every history through the predicted length at every odd order from 511 onward. At order 511 it requires at least 68,267 steps. Retaining the exact quotients raises this to 68,688 on paper. This concerns the span of allowed lags. It gives no runtime estimate and leaves the first failure and exact minimum undetermined.

## Read and reproduce

- [Manuscript PDF](paper.pdf) · [LaTeX source](paper.tex). The [asymptotic bound](paper.pdf#page=5), the sharper example and the transfer to implicit histories are additional paper results.
- [Original question and prior work](literature.md) · [Independent reconstruction](independent.md) · [Blind review](blind-review.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/707)
- The proof uses the [two-stage optimality theorem](../two-stage-threshold/README.md) and the [original polynomial model](../odd-threshold/lean/KPolynomial.lean).

With Python 3.10 or later, Git and Tectonic 0.17.0, run from the repository root.

```sh
python3 shared/manuscripts/check.py --build topics/two-stage-history/paper.tex
python3 topics/two-stage-history/independent.py
```

Expect `PASS` for the manuscript and a final `PASS` for the exact arithmetic. See the [verification record](verification.md) for the Lean build.

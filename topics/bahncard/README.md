# Bisection for risk-sensitive Bahncard

**🟩 Full · Lean 4.37.1** for [`Card.decision`](lean/BResolution.lean). See the [statement](lean/BDecision.lean), [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25653462.svg)](https://doi.org/10.5281/zenodo.25653462)

## What the search can guarantee

A customer can pay once for a permanent discount, without knowing when demand ends. For each possible duration, average the largest fraction $p=1-\delta$ of bills under the policy's own randomization. Compare this with the cheapest bill if the duration were known.

Himmelreich, Christianson and Wierman ask whether bisection recovers the optimal worst-case ratio in [§4, p. 247, right column after Theorem 4.1](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=9). Their [e-Energy paper](https://doi.org/10.1145/3744255.3811739) proposes a system of delay equations and uses a fixed Euler step of $0.01$.

- **Exact integration.** [Theorem 1](paper.pdf#page=2) proves convergence with a test for equality. For every $0<\beta<1$ and $0\le\delta<1$, one parameter gives an admissible global solution. Its policy attains the optimum against all continuous purchase CDFs, including those with mass at infinity. After $k$ comparisons the ratio bracket has width at most $(1-\beta)2^{-k}$.
- **Fixed Euler step.** [Theorem 2 and its proof](paper.pdf#page=9) disprove convergence to the optimum by tightening the bisection tolerance alone. For $\delta=0$ and any step $1/n$, the two choices of rate at the switch give limits strictly on opposite sides of the optimum. At $n=100$ and $\beta=1/2$ neither search ever encounters a tie.

The [proof](paper.pdf#page=3) replaces the inverse in each trial by a minimum over bill intervals. A [finite horizon](paper.pdf#page=5) decides the sign even when a strict overshoot takes much longer. We do not certify a numerical integrator at positive risk aversion, the notebook's different residual, or field savings in an energy system. See the [source and literature review](literature.md) and [issue #738](https://github.com/ProgramComputer/open-math-research/issues/738).

## Rebuild the manuscript

The [paper](paper.pdf) includes the full mathematical proof. To reproduce the PDF from [LaTeX](paper.tex), use Python 3.10 or later and Tectonic 0.17.0 with its default bundle. Run from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/bahncard/paper.tex
~~~

Expect `PASS` and byte agreement with the clean build. Add `--links` to check the citation targets with curl.

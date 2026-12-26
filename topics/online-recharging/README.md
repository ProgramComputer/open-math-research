# Optimal online peak control with on-peak recharging

**🟩 Full · Lean 4.37.1** for [`Recharge.guarantees`](lean/RResolution.lean). See the [joint statement](lean/RClaims.lean), [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25651586.svg)](https://doi.org/10.5281/zenodo.25651586)

## What can a controller guarantee?

A site observes net demand before each purchase. It knows an interval for each future demand but does not know the peak. A full battery can discharge or recharge during the billing window, with known power limits and charging losses. The online and offline controllers have the same device. We consider minimizing the final peak and maximizing the reduction from the original peak separately.

[Theorem 1](paper.pdf#page=3) gives the best competitive factor for each device and demand box. After each observation, complete all unseen slots with their lowest allowed demands. Let $D_i$ be this completion's nonnegative peak and $V_i$ its minimum offline peak purchase. At a proposed factor $\pi\ge1$, buy

- $\pi V_i$ to minimize the peak, or
- $D_i-(D_i-V_i)/\pi$ to maximize reduction.

If any controller can meet the guarantee, this one can. One path and its at most $T$ completions already force the optimal factor, where $T$ is the number of slots. [Proposition 9](paper.pdf#page=6) gives the finite maximum. Rational data admit a rational factor and forcing path. Randomization cannot improve the factor for expected peak on each fixed input.

The [proof](paper.pdf#page=3) allows negative net demands, curtailment and no terminal reserve. It charges only for the peak. The computation may be exponential. An [exact three-slot comparison](demo/README.md) shows how recharging improves both guarantees against the same offline battery. These are model guarantees. We have no field measurements.

## Question and prior work

Mo, Lin, Chen and Qin ask how to handle recharging in [peak minimization, §6.4](https://arxiv.org/pdf/2103.00005v3#page=15), [the later Automatica manuscript, §6](https://www.mhchen.com/papers/Online.PA.Storage.Automatica.26.pdf#page=10) and [peak reduction, §7](https://www.mhchen.com/papers/online.PDRM.e-Energy.21.pdf#page=10). They do not specify a unique recharge equation. [Section 2](paper.pdf#page=2) defines the model answered here. Bar-Noy, Johnson and Liu already gave [lossless horizon lower bounds](https://people.cs.pitt.edu/~kirk/cs3150spring2010/waoa08.pdf#page=8). See the [source comparison](literature.md) and [issue #735](https://github.com/ProgramComputer/open-math-research/issues/735).

## Reproduce

The [paper](paper.pdf) and [LaTeX source](paper.tex) include the complete proof. Use Python 3.10 or later and Tectonic 0.17.0 with its default bundle. From the repository root run

```sh
python3 -B shared/manuscripts/check.py --build topics/online-recharging/paper.tex
python3 -I -S topics/online-recharging/demo/exact.py
```

Expect `PASS` for a clean PDF match, then ten exact comparisons. The first row gives $70/53$ and $39/22$. Add `--links` to the manuscript command to test external citations with curl.

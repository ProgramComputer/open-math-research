# Plant optimality in offset-free economic MPC

**Disproof of Conjecture 2, equation (25).** A controller can converge to a strict local maximum of the true steady plant cost even with exact plant gradients, unique global solutions of every prediction problem and an exact state, input and adjoint turnpike. An alternative plant with the same measurements and gradients has a strict local minimum there. Its input estimate and modifier are locally attracted to that point. Both losses relative to the unique global optimum can be arbitrarily large.

**🟩 Full · Lean 4.37.0** checks the scalar counterexamples from the original steady optimization through the observation, optimization and feedback steps. [Separate statement](lean/PlantStatement.lean) · [Algorithm and hypotheses](lean/PlantQuestion.lean) · [Theorem](lean/PlantResolution.lean) · [Build, audit and replay](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25293418.svg)](https://doi.org/10.5281/zenodo.25293418)

Timm Faulwasser and Gabriele Pannocchia, [Toward a Unifying Framework Blending Real-Time Optimization and Economic Model Predictive Control](https://doi.org/10.1021/acs.iecr.9b00782), 2019. See [Algorithm 2 and Conjecture 2, printed p. 13591](https://github.com/oldyoungcoders/milestone-1/blob/5b8f477c08afec389b7c8fc300cab7635d0138fc/papers/empc/toward-a-unifying-framework-blending-real-time-optimization-and-economic-model-predictive-control.pdf#page=9) and the [manuscript, p. 25](https://scispace.com/pdf/toward-a-unifying-framework-blending-real-time-optimization-4onclk65fx.pdf#page=25). Problem (1) on printed p. 13584 defines the starred optimum by minimization.

## One run, three economic outcomes

For every real $a\ge 1$, every $0\lt\sigma\le 1$ and every even horizon $N\ge 4$, all three plants start at zero and settle in one step. The controller always applies input $1$. The plants differ in their output maps away from the observed inputs.

| Plant | Steady cost at input 1 | Unique best input | Minimum steady cost |
|---|---|---|---|
| Nominal | $0$, global minimum | $1$ | $0$ |
| First alternative | $0$, strict local maximum | $2$ | $1/3-4a$ |
| Second alternative | $0$, strict local minimum | $2$ | $2/3-16a$ |

The second alternative and the nominal plant also match in curvature at both sampled points. Longer horizons cannot certify economic optimality from these data. First-order stationarity holds throughout the comparison of limits. The theorem gives no estimate of losses at industrial plants.

[Proof](proof.md) · [Manuscript source](paper.tex) · [Source and prior work](literature.md) · [Independent reconstruction](independent.md) · [Blind review](blind.md) · [Tracking issue #563](https://github.com/ProgramComputer/open-math-research/issues/563)

ProgramComputer with assistance from OpenAI Codex. Both reviews were agent-assisted.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/plant-optimality/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

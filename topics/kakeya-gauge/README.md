# Planar Besicovitch sets at the iterated logarithm

**Theorem.** A single compact Lebesgue-null subset of the plane contains a unit segment in every direction and has zero Hausdorff measure for **both** gauges

$$
h(d)=d^2\log(1/d),\qquad g(d)=h(d)\log\log(1/d)
$$

for small diameters $d$. This answers the [question stated on p. 2 of Chen, Yan and Zhong](https://arxiv.org/pdf/2304.03633v2#page=2), attributed to [Keich](https://doi.org/10.1112/S0024609398005372).

**Formal verification** · 🟩 Full · Lean 4.37.1. See the [statement](lean/GaugeQuestion.lean), [theorem](lean/GaugeResolution.lean) and [verification record](verification.md).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25431827.svg)](https://doi.org/10.5281/zenodo.25431827)

Assigning different blocks of binary slope digits to short windows makes the cost of covering a window quadratic in its length. The construction spends that saving on the extra logarithm. Its disks have widely varying diameters. It respects the sharp obstruction for equal-size disks.

- [Proof](proof.md), [manuscript](paper.tex) and [sources and scope](literature.md)
- [Independent reconstruction](independent.md) and [fresh blind review](blind.md)
- [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/570)

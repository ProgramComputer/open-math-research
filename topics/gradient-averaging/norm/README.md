# Three gradient steps for which averaging strictly increases the worst-case gradient norm

**🟩 Full · Lean 4.37.1** for the dimension-free gradient-norm disproof [`Stationarity.resolution`](lean/NResolution.lean). See the [formal question](lean/NQuestion.lean), [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25660411.svg)](https://doi.org/10.5281/zenodo.25660411)

## What the benchmark misses

Can we tell from the worst-case gradient norm at the last iterate whether averaging will help? [Luner and Grimmer, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12) raise this question. The norm part of [Anonymous, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19) proposes that exceeding the Huber benchmark suffices.

**It does not.** Let $f$ be convex with $1$-Lipschitz gradient. Start within distance one of a minimizer. Run $x_{i+1}=x_i-h_i\nabla f(x_i)$ with

$$
h=(14/9,11/6,978/719),\qquad B=(1+\textstyle\sum_i h_i)^{-2}.
$$

For each fixed convex weight vector $\sigma$ on the four iterates, let $W_\infty(\sigma)$ be the supremum of $\Vert\nabla f(\sum_i\sigma_i x_i)\Vert^2$ over all such instances in all positive finite dimensions. Write $e_3$ for unit weight on the final point. [Theorem 1](paper.pdf#page=2) gives

$$
B<W_\infty(e_3)<(1+3\cdot10^{-9})B,
\qquad W_\infty(e_3)<W_\infty(\sigma)\quad(\sigma\ne e_3).
$$

All three steps are below two. A [three-dimensional run](paper.pdf#page=4) proves strict excess. A [uniform inequality](paper.pdf#page=5) forces the gradients of any run above the benchmark to be nearly constant. For weights close to $e_3$, [translating the query points](paper.pdf#page=7) saves enough starting distance to dilate the example and beat the last score. For the other weights a [scalar Huber function](paper.pdf#page=3) suffices.

The [paper](paper.pdf#page=8) also proves the failure in each fixed dimension $d\ge3$ and for every length $N\ge3$ by prepending positive steps of total length at most $10^{-14}$. These extensions are on paper only. The weights are chosen before seeing the trajectory. The [objective-gap disproof](../README.md) uses a different schedule and argument.

See the [literature search](literature.md), [directed review](review/README.md), [blind review](blind-review.md) and [issue #776](https://github.com/ProgramComputer/open-math-research/issues/776).

## Reproduce the calculations

Use Python 3.10 or newer with the standard library. From the repository root, run

~~~sh
cd topics/gradient-averaging/norm
python3 -B normcheck.py
python3 -B review/independent.py .
~~~

The first program checks five positive pivots and 20 ordered comparisons, 12 strict. The second checks five leading principal minors and prints `PASS`. Compare its [full output](review/independent.txt). The data are the [lower example](norm-lower.json) and [upper certificate](norm-upper.json).

To rebuild the [PDF](paper.pdf) from the [LaTeX source](paper.tex), install Tectonic 0.17.0 and the default bundle. From the repository root, run

~~~sh
python3 -B shared/manuscripts/check.py --build topics/gradient-averaging/norm/paper.tex
~~~

Expect `PASS` and an exact match to the checked PDF. Add `--links` to check the citation targets with curl.

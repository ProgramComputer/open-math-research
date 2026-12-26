# Three gradient steps for which averaging strictly increases the worst-case gap

**🟩 Full · Lean 4.37.1** for the dimension-free objective-gap disproof [`Average.resolution`](lean/GResolution.lean). See the [formal question](lean/GQuestion.lean), [verification record](verification.md) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25659842.svg)](https://doi.org/10.5281/zenodo.25659842)

## The last iterate can be the unique best output above the benchmark

If the worst objective gap at the last point of a gradient descent run exceeds the Huber lower bound, can a fixed convex average of the iterates do strictly better? This is the converse discussed by [Luner and Grimmer, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12) and the gap part of [Anonymous, §15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19).

**No.** Use convex functions with $1$-Lipschitz gradient, starting within distance one of a minimizer. Run $x_{i+1}=x_i-h_i\nabla f(x_i)$ with $h=(14/9,24/11,12/11)$. For fixed nonnegative weights $\sigma_0,\dots,\sigma_3$ of sum one, let $W_\infty(\sigma)$ be twice the worst objective gap at $\sum_i\sigma_i x_i$ over all such instances in all positive finite dimensions. Let $e_3$ put all weight on the last point. [Theorem 1](paper.pdf#page=2) gives

$$
W_\infty(e_3)\ge\frac{1173}{12500}>\frac{99}{1055}=\frac{1}{1+2\sum_i h_i},
\qquad
W_\infty(\sigma)\ge W_\infty(e_3)+\frac{80(1-\sigma_3)}{20093741}.
$$

A [three-dimensional example](paper.pdf#page=4) beats the benchmark. Three [inequalities valid in every dimension](paper.pdf#page=5) show that on every sufficiently bad run the tangent at the last point rises toward all previous iterates. The [supremum argument](paper.pdf#page=3) therefore needs no exact optimizer.

The [paper](paper.pdf#page=6) also proves failure in each fixed dimension at least three and on open sets of schedules for each length $N\ge3$. These extensions are on paper only. The example uses a step above two. It gives no conclusion for the gradient norm or for adaptive weights. See the [literature and priority check](literature.md), [directed review](review/review.md), [blind review](blind-review.md) and [issue #693](https://github.com/ProgramComputer/open-math-research/issues/693).

## Check the certificates and rebuild the paper

Use Python 3.10 or later. The two checks use the standard library. Run from the repository root.

~~~sh
python3 -B topics/gradient-averaging/verify.py
python3 -B topics/gradient-averaging/review/check.py
~~~

Expect 20 strict off-diagonal comparisons and 15 positive pivots. The second program checks all 25 ordered pairs including the diagonal, finds 15 positive leading minors and returns the unnormalized slope $40/20093741$. The inputs are the [coordinates](coordinates.json) and [multipliers](dual.json).

To rebuild the [PDF](paper.pdf) from the [LaTeX source](paper.tex), install Tectonic 0.17.0 with its default bundle.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/gradient-averaging/paper.tex
~~~

Expect `PASS` and byte agreement with a clean build. Add `--links` to check the citation targets with curl.

See the [earlier research notes](earlier.md) for the reductions, restricted cases and unsuccessful approaches.

# When does averaging improve the last gradient iterate?

**Historical research notes before the [three-step disproof](README.md)** · [Tracking issue 693](https://github.com/ProgramComputer/open-math-research/issues/693) · **⬜ None for these earlier partial arguments.** ProgramComputer used OpenAI Codex for the arguments, code and agent-assisted reviews. These are research notes on partial results. No priority claim.

Let $f$ be convex with $1$-Lipschitz gradient on a finite-dimensional Euclidean space, $f(0)=\min f=0$ and $\Vert x_0\Vert\le1$. For $N\ge1$ fixed positive steps put $x_{i+1}=x_i-h_i\nabla f(x_i)$. Write $W(\sigma)$ for the supremum of $f(\sum_i\sigma_i x_i)$ over **all** such instances and dimensions. One set of convex weights must work on every instance. With $e_N$ selecting the endpoint and $B=1/(2+4\sum_i h_i)$, does

$$
W(e_N)>B\quad\Longrightarrow\quad\min_{\sigma\ge0,\ \sum_i\sigma_i=1} W(\sigma)< W(e_N)
$$

hold for every positive schedule? No new gradients are queried. An answer would tell analysts of fixed schedules when output averaging can reduce a worst-case objective guarantee. These are mathematical guarantees, with no measured runtime or application benefit.

**A geometric restriction.** For steps in $[1,2]$ any obstruction above the benchmark must have gradients spanning at least three dimensions or satisfy $\nabla f(x_i)\cdot x_i>f(x_i)+\Vert\nabla f(x_i)\Vert^2/2$ at some visit. See the [planar contact theorem](oscillation/contact/planar-contact.md) and [independent review](oscillation/contact/review.md). This concerns maximizers over all dimensions. It does not settle averaging in a fixed dimension. A [conditional result in arbitrary dimension](oscillation/contact/first-face.md) excludes first ties with just two labels in an all-contact obstruction when neither initial run receives flow from a later run. See the [review](oscillation/contact/first-review.md).

**A flow restriction.** With the same steps, if the first new gradient fails the contact equality, [every reduced optimal dual must send flow back](oscillation/returns/second-contact.md) to one of the first two constant-gradient runs from a later run. For all steps at least one, a [rank-one minimized dual Hessian with no reverse arcs](oscillation/returns/rank-limit.md) forces every visit to be a contact. Neither result proves the existence of a dual with this support. The [independent review](oscillation/returns/review.md) supplies a direct deletion argument and explains why a scalar test fails. The proofs now include that argument and correct the index in the adjoint sum.

This is the objective-gap part of [Conjecture 1, §15, p. 19, 20 December 2026](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19) in an [anonymous candidate release](https://doi.org/10.5281/zenodo.25459872), and follows the prose before [Luner and Grimmer, Conjecture 3.3, arXiv v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12). See the [journal reference](https://doi.org/10.1287/moor.2024.0449). We have not verified the typography of the journal display. The displayed comparison with $B$ in v4 is stronger and fails by the Huber example. See [Fithian, Niazadeh and Nuti, Appendix C, Problem 24](https://ericfithian.com/papers/Solving_Open_Problems_in_Operations_Research_using_AI.pdf#page=33). For one and two steps the anonymous release gives an **external proof reported, independent check pending**. We study the remaining all-length question.

## Results and limitations

Write $U=W(e_N)$ and let $U_1$ be the worst endpoint gap on the line.

* [Separation test](summary.md) and [joint semidefinite program](history.md). A counterexample would have one endpoint-maximizing trajectory that minimizes $f$ at the endpoint over the convex hull of its iterates. A single convex program also optimizes the output weights. [Comparison with prior work](averaging-screen.md) covers interpolation, minimax and the affine optimum.
* [Dimension matters](gap-example.md). For steps $(9/5,19/10,6/5)$ averaging strictly loses in dimension one. The average $(x_1+9x_3)/10$ strictly improves the worst guarantee in every dimension at least two. A second, four-dimensional witness shows why a direct upper bound by $B$ on the constrained endpoint value cannot work. See the [independent review](history-review.md).
* [Final-step cutoff](prefix-affine.md). If the prefix satisfies the specified potential inequality, a single threshold gives the exact endpoint value and optimal convex and affine outputs. In unrestricted dimension, sharpness at that threshold characterizes the prefix condition. See the [review](prefix-review.md). Arbitrary prefixes need not satisfy that condition.
* [All lengths on the line](oned.md). If $0<h_i\le2$ and $U_1>B$, a small fixed move toward a mixture of $x_0$ and $x_m$ strictly improves $U_1$, where $m$ is the last index with $h_m\ge1$. For this step range no convex mixture of scalar maximizers can obstruct averaging when $U>B$. [Scalar review](scalar-review.md).
* [A step at any position](junction.md). Suppose the prefix satisfies (P) and the suffix endpoint alone attains its Huber benchmark. Varying the step between them gives the exact worst endpoint gap and a strictly improving average whenever $U>B$. Both hypotheses are necessary at the critical step in unrestricted dimension. A [recursive bound](recursion.md) applies to all schedules but can be inconclusive. [Junction review](junction-audit.md).
* [Sharp scalar crossings](saturation.md). Fix a prefix, a distinguished step $1+b>1$, and a suffix. Call the crossing sharp if the scalar witness crossing zero at this step attains $U$. A prefix interval and the suffix benchmark test characterize all such $b$. Only the smallest sharp value can still obstruct averaging above $B$. For the prefix $(3/2,7/4,3/4)$ the [finite-pair test](finite-gap.md) fails to imply the primitive condition, yet averaging improves the endpoint throughout its sharp range, including the smallest value. [Finite-pair review](finite-gap-review.md) and [interval review](saturation-review.md).
* [Endpoint variation](dual/variation.md) and [terminal contact](dual/terminal.md). If averaging fails above $B$, each previous lifted value on an obstructing trajectory is strictly larger than the last one. All maximizers share a tight terminal interpolation constraint at the minimizer, and their gradient affine hulls contain zero.
* [Every optimal affine output](dual/affine-output.md) has an explicit formula in terms of an optimal dual for the shorter history problem. If the endpoint minimizes worst-case error over **affine** combinations, each step obeys $h_i<2+\sum_{j<i}h_j$. The argument leaves open the corresponding question for convex combinations. The [independent review](dual/review.md) also treats sharp final crossings.
* [Gradient runs](wedge/block-star.md). In a hypothetical obstruction, after eliminating flow out of the final site, some positive dual arc must join two distinct runs before the last run. This holds for all positive steps.
* [Three contact gradients](wedge/three.md) and [one noncontact](wedge/noncontact.md). When all steps lie in $[1,2]$, any obstructing maximizer must use at least four distinct gradients, even if it revisits some of them. The [independent review](wedge/review.md) also gives a separate proposed geometric argument in one case.
* [Explicit averaging weights](oscillation/direct.md). Suppose all steps lie in $[1,2]$, $S=\sum_i h_i\ge128$ and $m>0$ solves $m^2=(1+1/20000)S+m$. If $U\ge1/(2m^2)$, a fixed convex average improves on the last iterate. One branch of the proof gives an unconditional improvement by constructing a difficult endpoint instance from oscillating coordinates. The [independent review](oscillation/direct-review.md) gives its objective function.
* [Terminal demand](oscillation/general-mass.md). In the same step range, for any length, suppose an obstruction has a history certificate with vanishing initial coefficient $d=0$. Its normalized demand must lie sufficiently far from the last iterate on average. For [demand only at the last history site](oscillation/last-mass.md), $1+\sum_{i<N-1}h_i<1024$. See the [independent review](oscillation/mass-review.md).

**Still open.** The explicit threshold leaves a gap above $B$ even for steps between one and two. Can an endpoint maximizer above $B$ minimize the objective over its iterate hull at the smallest sharp crossing for another prefix? What if $U$ exceeds $B$ and every single-crossing witness? The scalar argument also leaves larger steps open on the line. These results concern the objective gap only.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The following commands use only the standard library. Run them from this directory.

| Command | Expected result |
| --- | --- |
| [`python3 -B check_gap_example.py`](check_gap_example.py) | `5/108 < 951/20000 < 7/125 < 119/2000` after the scalar, projection and matrix checks |
| [`python3 -B history_audit.py`](history_audit.py) | `All exact checks passed.` after an independent reconstruction |
| [`python3 -B check_oned.py 6`](check_oned.py) | `6 [19530, 137256, 597870, 4695, 4725]` after 19,530 schedules on the [five-step-size grid](oned.md#finite-regression-checks) |
| [`python3 -B check_junction.py`](check_junction.py) | `37422 passed` for the rational substitutions and additional checks of the recursive example |
| [`python3 -B check_finite_gap.py`](check_finite_gap.py) | Scaled weak and primitive residuals `11650` and `-290` |
| [`python3 -B dual/check_affine.py`](dual/check_affine.py) | `Exact prefix tests 3600` |
| [`python3 -B dual/check_review.py`](dual/check_review.py) | `Full quadratic probes and prefix tests (116, 13)` and the terminal kernel and certificate checks |
| [`python3 -B wedge/check_rows.py`](wedge/check_rows.py) | Initial, strict, alternating and reduced identities pass |
| [`python3 -B wedge/check_review.py`](wedge/check_review.py) | Includes 192 strict row tests and 56 block pivots |
| [`python3 -B wedge/check_geometry.py`](wedge/check_geometry.py) | 790 geometries, 3160 benchmark tests and 3160 interpolable line maximizers |
| [`python3 -B oscillation/returns/check_second.py`](oscillation/returns/check_second.py) | 112 derivative cases, five exit-mass counts and two transverse counts |
| [`python3 -B oscillation/returns/review/check.py`](oscillation/returns/review/check.py) | 608 Hessian rows, 576 run tests, 132 deletions and three kernel tests |
| [`python3 -B oscillation/check_direct.py`](oscillation/check_direct.py) | 2006 ordered interpolation comparisons and 20 distance identities |
| [`python3 -B oscillation/check_projection.py`](oscillation/check_projection.py) | 36048 support tests on 76 schedules and 18 residual identities |
| [`python3 -B oscillation/check.py`](oscillation/check.py) | 80 dual and distance tests |
| [`python3 -B oscillation/check_general.py`](oscillation/check_general.py) | 54 rational probes |
| [`python3 -B oscillation/check_review.py`](oscillation/check_review.py) | 16662 reverse-arc checks and 132 endpoint tests |

The [sharp-crossing checker](check_saturation.py) additionally needs SymPy 1.14.0. With `uv` available, run

```sh
uv run --no-project --no-cache --with sympy==1.14.0 python -B check_saturation.py
```

Expect `PASS. Positive flow, quadratic identity and matching relaxed equality.` The symbolic and integer certificates check the stated algebra. The finite grids test examples. The universal reductions and interpolation arguments are on paper. Review hashes identify the original drafts before the clarifications linked above.

For an optional numerical comparison of [the program](output_sdp.py) with a direct formulation, install NumPy 2.5.5, CVXPY 1.10.0 and Clarabel 0.11.1 in a compatible Python environment. Run `python3 -B history_audit.py --sdp`. The largest absolute discrepancy in the recorded run was below $2\cdot10^{-8}$. Numerical agreement does not certify a bound.

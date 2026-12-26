# When does averaging improve the last gradient iterate?

**Open** · [Tracking issue 693](https://github.com/ProgramComputer/open-math-research/issues/693) · **Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the arguments, code and agent-assisted reviews. These are research notes on partial results. No priority claim.

Let $f$ be convex with $1$-Lipschitz gradient on a finite-dimensional Euclidean space, $f(0)=\min f=0$ and $\Vert x_0\Vert\le1$. For $N\ge1$ fixed positive steps put $x_{i+1}=x_i-h_i\nabla f(x_i)$. Write $W(\sigma)$ for the supremum of $f(\sum_i\sigma_i x_i)$ over **all** such instances and dimensions. One set of convex weights must work on every instance. With $e_N$ selecting the endpoint and $B=1/(2+4\sum_i h_i)$, does

$$
W(e_N)>B\quad\Longrightarrow\quad\min_{\sigma\ge0,\ \sum_i\sigma_i=1} W(\sigma)< W(e_N)
$$

hold for every positive schedule? No new gradients are queried. An answer would tell analysts of fixed schedules when output averaging can reduce a worst-case objective guarantee. These are mathematical guarantees, with no measured runtime or application benefit.

This is the objective-gap part of [Conjecture 1, §15, p. 19, 20 December 2026](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19) in an [anonymous candidate release](https://doi.org/10.5281/zenodo.25459872), and follows the prose before [Luner and Grimmer, Conjecture 3.3, arXiv v4, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12). See the [journal reference](https://doi.org/10.1287/moor.2024.0449). We have not verified the typography of the journal display. The displayed comparison with $B$ in v4 is stronger and fails by the Huber example. See [Fithian, Niazadeh and Nuti, Appendix C, Problem 24](https://ericfithian.com/papers/Solving_Open_Problems_in_Operations_Research_using_AI.pdf#page=33). For one and two steps the anonymous release gives an **external proof reported, independent check pending**. We study the remaining all-length question.

## Results and limitations

* [Separation test](summary.md) and [joint semidefinite program](history.md). A counterexample would have one endpoint-maximizing trajectory that minimizes $f$ at the endpoint over the convex hull of its iterates. A single convex program also optimizes the output weights. [Comparison with prior work](averaging-screen.md) covers interpolation, minimax and the affine optimum.
* [Dimension matters](gap-example.md). For steps $(9/5,19/10,6/5)$ averaging strictly loses in dimension one. The average $(x_1+9x_3)/10$ strictly improves the worst guarantee in every dimension at least two. A second planar witness shows why a direct upper bound by $B$ on the constrained endpoint value cannot work. See the [independent review](history-review.md).
* [Final-step cutoff](prefix-affine.md). If the prefix satisfies the specified potential inequality, a single threshold gives the exact endpoint value and optimal convex and affine outputs. In unrestricted dimension, sharpness at that threshold characterizes the prefix condition. See the [review](prefix-review.md). Arbitrary prefixes need not satisfy that condition.

## Reproduce the three-step checks

Use Python 3.10 or later with assertions enabled. The exact checks use only the standard library. Run each command here.

```sh
python3 -B check_gap_example.py
python3 -B history_audit.py
```

The [first checker](check_gap_example.py) verifies the scalar bounds, two projection examples and matrix identity. Expect `5/108 < 951/20000 < 7/125 < 119/2000`. The [independent reconstruction](history_audit.py) ends with `All exact checks passed.`

For an optional numerical comparison of [the program](output_sdp.py) with a direct formulation, install NumPy 2.5.5, CVXPY 1.10.0 and Clarabel 0.11.1 in a compatible Python environment. Run `python3 -B history_audit.py --sdp`. The largest absolute discrepancy in the recorded run was below $2\cdot10^{-8}$. Numerical agreement does not certify a bound.

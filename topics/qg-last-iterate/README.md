# Sharp last-iterate error for decreasing subgradient steps

A subgradient step can increase the objective. Even so, the point returned after **any** number of steps satisfies the exact error bound conjectured by Goujaud, Taylor and Dieuleveut. The algorithm needs no stopping horizon or optimal value.

[Paper, Theorem 1 and proof on pp. 1–3](paper.pdf#page=1) · [LaTeX](paper.tex) · [Original conjecture A.3, p. 18](https://arxiv.org/pdf/2205.15033v1#page=18) · [Literature and attribution](literature.md) · [Issue #675](https://github.com/ProgramComputer/open-math-research/issues/675)

## The guarantee

Let $f$ be a real-valued convex function on Euclidean space with nonempty minimizer set $X_{\ast}$ and minimum $f_{\ast}$. Suppose $L>0$ and $f(y)-f_{\ast}\le (L/2)d(y,X_{\ast})^2$ for all $y$. Start at any $x_0$. Use any $g_i\in\partial f(x_i)$ and set

$$
u_0=1,\qquad u_{i+1}=\frac{u_i}{2}+\sqrt{(u_i/2)^2+2},\qquad
x_{i+1}=x_i-\frac{g_i}{L u_{i+1}}.
$$

For every $n\ge0$,

$$
f(x_n)-f_{\ast}\le \frac{L}{2u_n}d(x_0,X_{\ast})^2.
$$

The proof moves an auxiliary point along the same subgradients. Convexity compares the last value with earlier ones. The weights make the earlier terms cancel, even when the objective increases. The authors’ one-dimensional example attains equality at each prescribed horizon. This certifies the worst case of this schedule. It gives no measured runtime improvement or comparison with the best possible algorithm.

## Formal verification

🟩 Full · Lean 4.37.1 checks Conjecture A.3, equation (26), including the distance to the full minimizer set.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25606484.svg)](https://doi.org/10.5281/zenodo.25606484)

[Distance statement](lean/DistanceQuestion.lean) · [Distance theorem](lean/DistanceProof.lean) · [Comparator theorem](lean/Solution.lean) · [Build and verification](verification.md) · [Blind review](blind-review.md) · [Independent manuscript review](reader-review.md)

The equality example and the scalar asymptotic are on paper. ProgramComputer used OpenAI Codex for research, writing, Lean development and agent-assisted reviews.

## Rebuild the paper

Install Python 3 and Tectonic 0.17.0 with the TeX bundle. From the repository root run

```sh
python3 -B shared/manuscripts/check.py --build topics/qg-last-iterate/paper.tex
```

Expect `PASS topics/qg-last-iterate/paper.tex` and a byte-for-byte PDF match. The [verification instructions](verification.md#clean-build-and-kernel-replay) cover the two Lean exports.

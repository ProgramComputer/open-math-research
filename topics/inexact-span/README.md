# Sharp asymptotic lower bound for inexactly smooth span methods

🟩 **Full · Lean 4.37.1** for [Conjecture 4.4](https://arxiv.org/pdf/2606.01505v2#page=19) of Aaron Zoll and Benjamin Grimmer.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25737338.svg)](https://doi.org/10.5281/zenodo.25737338)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

A method can use every gradient it has seen. We construct a convex objective and one fixed subgradient oracle that reveal at most one new coordinate per query. A different quadratic penalty on each mixing weight controls both the rate of disclosure and the required smoothness.

Let $m=N+1$, $\kappa,D>0$ and $0\le q\le1$. For any starting point in dimension $d\ge m$, there is an objective with a minimizer at distance $D$. It satisfies [the inexact upper model (1.4)](https://arxiv.org/pdf/2606.01505v2#page=2) with $L(\delta)=\kappa/\delta^q$. Every method obeying the [subgradient span rule](https://arxiv.org/pdf/2606.01505v2#page=14) satisfies the bound in Theorem 1 of the paper,

$$
f(x_N)-f(x_*)\ge
\frac{1-1/(2m)}{(1+1/\sqrt m)^2}
\frac{(1+q)^{(q-1)/(1+q)}}{q^{q/(1+q)}}
\frac{\kappa^{1/(1+q)}D^{2/(1+q)}}{m^{(2-q)/(1+q)}} .
$$

Use $0^0=1$ at $q=0$. The first factor tends to one. This gives the proposed leading coefficient for the intermediate exponents. The endpoints were known. The bound does not determine the finite-horizon optimum for $0<q<1$ or the sharp constant for the smaller class with a fixed Hölder gradient bound.

## Reproduction

With Python 3, Tectonic and its TeX bundle, run the following at the repository root. The checker should report a clean build and a matching PDF.

~~~sh
python3 -B shared/manuscripts/check.py --build --links topics/inexact-span/paper.tex
~~~

For the formal proof, follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). [Issue #847](https://github.com/ProgramComputer/open-math-research/issues/847) records the source search. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

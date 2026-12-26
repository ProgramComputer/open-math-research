# Two singular values beat every scaling in one gradient step

**Disproof of [Conjectures 4.1 and 4.2, pp. 3046–3047](https://research.dial.uclouvain.be/server/api/core/bitstreams/61e5c6e9-4fcc-4a40-9b61-7f1392ec693a/content#page=14)** in the [2024 SIAM paper by Bousselmi, Hendrickx and Glineur](https://doi.org/10.1137/23M1575391). Both versions of the proposed scalar reduction fail.

**Formal verification** 🟩 Full · Lean 4.37.1 checks the simultaneous counterexample at $m=0$ from the original function and operator conditions.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25644134.svg)](https://doi.org/10.5281/zenodo.25644134)

Take one gradient step of length $25/18$ on $F(x)=g(Mx)$, starting within unit distance of a minimizer. Require $g$ to be $11/27$-strongly convex with $1$-Lipschitz gradient. Every scalar contraction $M=\alpha I$ in every dimension gives error at most $243/3200$. This is also the value predicted by the formula for symmetric contractions with spectrum in $[0,1]$.

With $M=\mathrm{diag}(2/3,1)$ and $x_0=(12,5)/13$, put

$$
g(y)=\frac{\Vert y\Vert ^2}{2}-\frac{8}{27\cdot325}\max\lbrace 18y_1+y_2-4,0\rbrace ^2.
$$

The tilted line where curvature changes lets the two coordinates affect one another. The error exceeds the prediction by exactly $120519325547/1894275102844800$. The example is admissible in both the symmetric and the general class. It leaves their true worst errors undetermined.

- [Written proof, Theorem 1](paper.pdf#page=2) and [LaTeX source](paper.tex)
- [Independent specification](lean/LQuestion.lean), [Lean proof](lean/LSolution.lean) and [build, kernel replay and review records](verification.md)
- [Source history and prior-work search](literature.md) and [issue #690](https://github.com/ProgramComputer/open-math-research/issues/690)

To check the arithmetic, use Python 3.8 or newer. For the manuscript, install Tectonic and Python 3.10 or newer. Run from the repository root.

```sh
python3 topics/linear-composition/check.py
python3 topics/linear-composition/independent_check.py
python3 -B shared/manuscripts/check.py --build --links topics/linear-composition/paper.tex
```

Both arithmetic checks print the exact excess. The manuscript check compares a clean PDF build with the committed PDF and checks citations, links and review records. Network access is needed for external links and any uncached TeX inputs.

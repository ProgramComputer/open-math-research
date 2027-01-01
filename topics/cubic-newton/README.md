# Cubic Newton descent in several variables

**Disproof.** The proposed $5/12$ descent bound fails in the plane, even when the cubic model has a unique global minimizer.

**Formal verification** 🟩 Full · Lean 4.37.1 · [Theorem](lean/Resolution.lean) · [Verification record](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25870167.svg)](https://doi.org/10.5281/zenodo.25870167)

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Independent statement](comparison.md) · [Blind review](blind-review.md) · [Literature](literature.md) · [Issue #1014](https://github.com/ProgramComputer/open-math-research/issues/1014)

## The conjecture

Rubbens, Bousselmi, Hendrickx and Glineur conjectured in [Remark 16, p. 32](https://arxiv.org/pdf/2506.22764v1#page=32) that [Theorem 7, p. 30](https://arxiv.org/pdf/2506.22764v1#page=30) extends to all dimensions. For a twice differentiable function with $M$-Lipschitz Hessian, let $y$ minimize the quadratic Taylor model at $x$ plus $M\lVert y-x\rVert^3/6$. The proposed extension of (49) requires

$$
f(x)-f(y)\ge\frac{5}{12\sqrt M}\lVert\nabla f(y)\rVert^{3/2}.
$$

## The counterexample

Take $x=(0,0)$, $M=1$ and

$$
f(u,v)=-\frac{u}{1000}-\frac{499u^2}{2000}
+\frac{-3(u^3-3uv^2)+4(3u^2v-v^3)}{30}.
$$

The term in $u^2v$ vanishes on the step line but contributes to the gradient perpendicular to it. [Lemmas 1 and 2](paper.pdf#page=2) prove that $y=(1,0)$ uniquely minimizes the model and that the Hessian has Lipschitz constant one. The [strict comparison](paper.pdf#page=3) is

$$
f(x)-f(y)=\frac{701}{2000}
<\frac{5}{12}\left(\frac45\right)^{3/4},
\qquad \nabla f(y)=(-4/5,2/5).
$$

This rules out importing the one-dimensional descent constant into a general convergence proof. The objective is unbounded below. The univariate result stands, and this example does not decide the separate rate (50) for objectives bounded below or the best multivariate constant.

## Reproduce the checks

From the repository root, use Python 3.10 or later for the independent exact calculation. For the PDF comparison, also install Tectonic 0.17.0 and curl, with network access for the citations.

~~~sh
python3 topics/cubic-newton/check.py
python3 shared/manuscripts/check.py --build --links topics/cubic-newton/paper.tex
~~~

The first command checks the polynomial identities and strict comparison with rational arithmetic. The second checks the reviewed sources, citations and compiled PDF. See the [Linux build and replay instructions](verification.md#clean-build-and-kernel-replay) for the full Lean proof and independent kernel checks.

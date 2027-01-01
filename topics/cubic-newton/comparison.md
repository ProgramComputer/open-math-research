# Independent specification of the one-step claim

I prepared [`CubicStep.Claim`](lean/NewtonClaim.lean) directly from the sources
below, without reading a proposed counterexample, proof or review. This
agent-assisted comparison checks the statement only. The file contains
definitions and no proof. I did not run a build or compare an exported
theorem. The SHA-256 digest of the specified file is
`9a1dc8531861a04da7390f3381a7900964507d3b77162be557033a7055e05b8d`.

## Source and scope

Anne Rubbens, Nizar Bousselmi, Julien M. Hendrickx and François Glineur,
[*Performance Estimation of second-order optimization methods on classes
of univariate functions*, arXiv:2506.22764v1, 28 June 2025](https://arxiv.org/abs/2506.22764v1),
give the cubic regularized Newton step (CNM) and Theorem 7 in
[§5.1, p. 30](https://arxiv.org/pdf/2506.22764v1#page=30).
[Remark 16, p. 32](https://arxiv.org/pdf/2506.22764v1#page=32)
conjectures a multivariate extension and explicitly identifies the norm
of the gradient as the replacement for the absolute derivative in (49).
The cubic family in their numerical test supplies evidence for the
conjecture. It does not restrict its quantifiers.

For a twice differentiable objective $f$ on $\mathbb R^d$ with
$M$-Lipschitz Hessian, $M>0$, write $g=\nabla f$ and $H=\nabla^2 f$.
Given the current point $x$, put $s=z-x$ and define

$$
m_x(z)=f(x)+\langle g(x),s\rangle
+\tfrac12\langle s,H(x)s\rangle+\tfrac M6\lVert s\rVert_2^3.
$$

The proposed extension of (49) requires every global minimizer $y$
of $m_x$ to satisfy

$$
f(x)-f(y)\ge \frac{5M}{12}
\left(\sqrt{\frac{\lVert g(y)\rVert_2}{M}}\right)^3.
$$

The multivariate conventions follow the paper's reference [39], Yurii
Nesterov and B. T. Polyak, [*Cubic regularization of Newton method and
its global performance*](https://doi.org/10.1007/s10107-006-0706-8),
*Mathematical Programming* **108** (2006), 177–205. Their notation on
p. 180 specifies the Euclidean and spectral norms. In §2, p. 181,
(2.1) gives the Hessian bound and (2.4) the global minimization,
omitting the constant $f(x)$. Here their set $F$ is the entire plane
and both their Lipschitz bound $L$ and model parameter $M$ are one.

## Definition check

1. `Vec`, `dot` and `normSq` give two real coordinates, their standard
   inner product and the sum of the squared coordinates. All norm
   calculations use this explicit Euclidean formula. `Sym` stores the
   entries $H_{11},H_{12},H_{22}$, and `act` uses the same off-diagonal
   entry in both rows. This parametrizes every real symmetric two-by-two
   matrix.
2. `IsGradient` and `IsHessian` specify Fréchet derivatives on the
   entire plane. At each $x$ their linear parts in $h$ are
   $\langle g(x),h\rangle$ and $H(x)h$, respectively. These maps are
   continuous by their coordinate formulas. For each $\varepsilon>0$,
   a single $\delta>0$ works for every displacement with
   $\lVert h\rVert_2^2<\delta^2$. Taking nonnegative square roots bounds
   the scalar absolute remainder or vector remainder norm by
   $\varepsilon\lVert h\rVert_2$. At $h=0$ both remainders vanish.
   For $h\ne0$, dividing by $\lVert h\rVert_2$ and using any positive
   tolerance, for example half the desired tolerance, gives the usual
   limit zero. Conversely the limit implies each squared bound.
3. `HessianLipschitz` tests every $x,y,v$. Taking square roots gives
   $\lVert(H(x)-H(y))v\rVert_2\le\lVert x-y\rVert_2\lVert v\rVert_2$.
   Restriction to unit vectors gives the operator norm bound.
   Homogeneity gives the converse, including $v=0$. In particular the
   Hessian is continuous. The source requires an admissible Lipschitz
   bound, with no requirement that it be the smallest possible one.
4. `model f g H x z` gives $m_x(z)$ with $M=1$.
   `Real.sqrt` of the squared displacement gives the Euclidean radius.
   The comparison with every $z\ne y$ makes $y$ the unique global
   minimizer of the model. Uniqueness strengthens the counterexample
   and removes any dependence on how CNM resolves ties. It imposes
   no minimization condition on $f$ itself.
5. The last conjunct compares the actual decrease with the proposed
   lower bound, using strict $<$. The inner `Real.sqrt` gives
   $\lVert g(y)\rVert_2$ and the outer one its square root. The cube
   applies to that outer root, with coefficient $5/12$. The gradient
   is evaluated at the new point $y$.

A proof of this existential statement would refute the universal
extension of (49) by taking $d=2$, $M=1$ and $x_0=x$. The univariate
theorem remains unaffected. The extra assumption that $f$ is bounded
below enters (50) only. The specification makes no claim about the
multivariate analogue of that separate rate bound.

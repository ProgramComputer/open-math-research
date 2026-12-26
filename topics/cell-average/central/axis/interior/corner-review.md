# Independent review of localization at the corners

Agent-assisted open review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). **Pass for the [localization proposition](corner.md).** No Lean or Rocq verification.

## Scope

I compared the proposition with [Cui, Ding and Wu, Conjecture 3.2, v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) and the [deformation](../../deformation.md). The problem here concerns total degree, $\theta=0$ and $\lfloor k/2\rfloor=2m-1$ with $m\ge2$. The conclusion restricts real triples with $(s,t)\in[0,1)^2$ and $C_m<z\le\lambda$. A counterexample in this regime gives a triple at some $z<\lambda$ by the deformation. A compact range of both scaled coordinates remains to investigate. The proposition gives neither an effective upper bound nor a verdict on the original conjecture.

## Checks of the argument

- **Uniform lower bound.** In the [original normalization](../../criterion.md#1-constructing-the-kernel), the proportion of the last term at $(1,1)$ is $r_m(z)/\sum_i r_i(z)$. The ratio calculation in the deformation bounds this below by $r_m(\lambda)$. The finite strict estimates and the lower limit of at least $1/4$ give a uniform margin above $1/5$. Thus the factor $-1/4$ for the other summands leaves a uniform positive fraction at $(1,Y)$. Nonnegative Legendre coefficients bound the derivative by $M q(1,1)$. Exchange proves the other lower bound.
- **Normalization and parity.** The coefficient of $P_{2m}'(X)$ in $Q_z$ is $z^2/[(z-M)(z-1)]$. Hence $A_{m0}=1$ and $\kappa_z q(1,1)=\gamma$. The averaged full determinant differs from $U$ times the squared determinant for $p,Vp^\ast$ by $q(Y,X)Yp(s,V)/(V-t)$. Here $p(s,t)=0$ follows from $A_z(s,t)=0$ even if $x=0$. The multiplier has degree at most $2m-3$. There is no division by $x$ or $y$. Changing the path adds a determinant with one mixed divided-difference column and one column $(q,q^\ast)$. Its integral vanishes by the same degree bound. This permits ordering $a\ge b$ without assuming that the squared equations are symmetric.
- **Contraction.** I checked integration by parts, the endpoint correction and all three branches in (2). The exceptional column uses the Wronskian with degree $2k+1$ for $k<m$ and degree $2m-1$ for $k=m$. The constant terms before the endpoint correction are respectively $B_k-(2k+1)=C_k$ and $N+2m=M$. In (3) the $G_y$ terms contain a common-zero factor. The two endpoint averages together contribute $q(1,1)[q(1,x)-xq(x,1)]$ after scaling by $u^2v^2$.
- **Uniform estimates.** Differentiating the energy in (4) gives $-K'(Y')^2/K^2\ge0$ on the stated half interval. The terminal values follow from the central binomial estimates. Integration from the endpoint controls $T_n+1$ for $nu\le1$. In (5) the bound when $kv\le1$ and $k<j<m$ follows from $(kv)^2/\sqrt{jv}\le(kv)^{3/2}$. The two ranges of (4) give $\sum_i |\beta_i|u^2|c_i|=O(u)$, essential for the exceptional column. In (7) the ordinary row sum on constants is exactly $\alpha_i(z-N)/(z-B_j)$, eliminating a possible $\log m$ loss.
- **Oscillation.** I requested and verified the explicit upper index in Section 3. On $\epsilon m\le n\le 2m+2$ the accumulated error from replacing two transfers by the double rotation is $O_\epsilon(1/\sqrt a)$ since each step costs $O_\epsilon(1/(n\sqrt a))$. Inversion costs $1/(2u)$, also at $x=0$. The weight $nu/\sqrt a$ has supremum and total variation $O(\sqrt a)$ on this range. This gives the derivative partial sums $O_\epsilon(1/u)$. The tail coefficients have a single support cutoff whose jump is within the variation bound. The omitted end ranges cost $O(\sqrt\epsilon)$ after normalization, so the two successive limits are valid.
- **Dominance.** If $b\to\infty$, substituting both instances of (10) gives an error term $O(\eta_x/(ab))$. For bounded $b$ the transfer at $y$ gives the required variation for both $v^2c_i(y)/\sqrt b$ and $vD_{i,m}(y)$. This yields the stronger $\eta_y=o(a^{-1/2})$ and removes the factor $\sqrt a$ in (10). In (3) grouping all positive $j=m$ terms and all negative $k=m$ terms separately uses both common-zero equations. The remaining negative $j=m$, $l<m$ contribution divided by $\sqrt{ab}$ is $O(b^{-3/2})$ for diverging $b$ and $o(b^{-3/2})$ for bounded $b$. The Wronskians then give the claimed limit $1$, excluding any sequence of triples with $a\to\infty$.

## Reproduction

I used Python 3.13.5 with assertions enabled. The first two scripts use the standard library. The independent [determinant comparison](corner-review.py) uses SymPy 1.14.0. Run in this directory.

~~~sh
python3 -B ../../infinity.py
python3 -B identities.py
python3 -B corner-review.py
~~~

The [scalar check](../../infinity.py) passed for $1\le m<100$ and the [transfer checks](identities.py) passed all 12 tests. The last command printed seven passes for $2\le m\le8$. For each $m$ I used $z=M+1/2$ and checked $Q_z(1,1)>z^2$, placing it below $\lambda$. The script rebuilds $q$ from the original kernel, computes both divided-difference determinants directly by monomial moments and compares them modulo the lifted squared equations. It also checks path exchange and (3) modulo $(q,q^\ast)$ by exact rational polynomial reduction. The choice $Z_0=0$ fixes a free additive multiple of the first solution in this algebraic test. The finite comparisons supplement the all-order argument.

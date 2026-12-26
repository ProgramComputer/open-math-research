# Independent review of the horizontal sides and interior reduction

26 December 2026. Agent-assisted mathematical and Lean source review for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). I checked the two auxiliary polynomials against `AuxTest`, the correction and exclusion against `SpatialTest`, and the last implication against the total-degree part of [Cui, Ding and Wu, Conjecture 3.2, printed p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). I did not rebuild or replay Lean.

**Verdict.** Both horizontal estimates and the conditional implication pass. For $0<d<c$ and $cC_n<1$, where $C_n=(n+1)(n+2)/2$, the odd estimate includes the corners. The even estimate requires $|x|<1$. This is sufficient because the [vertical result](side-review.md) excludes all four corners.

**Odd degree.** On $y=\pm1$ the shifted odd kernel contributes the same value at both signs. Subtracting the corner value cancels the constant term. The loss from one is

$$
\sum_{j=1}^{\lfloor n/2\rfloor} w_j(d,c)(1-r_{2j}(x)).
$$

Swapping parameters is valid in the kernel identity and the odd sum estimate. Neither requires normalization or a particular ordering of the two positive parameters below the pole. The weights are positive, their displayed sum without the kernel factors is below $3/4$, and $r_{2j}(x)\ge-1/4$. Hence the loss is less than $15/16$, including the empty sum at $n=1$.

**Even degree.** Write $M=C_n$, $A=C_{n-2}$ for $n\ge2$. I independently expanded the identity

$$
(1-6d)(1-cA)-(1-c)(1-cM)
=6(c-d)(1-cA)+2c(n-2)+c^2(n-2)(5n+1)/2.
$$

Every term on the right is nonnegative. As $6c<1$, we have $3(1+c)<8(1-c)^2$. Combining the identity with $4n(n-1)<4n^2-1$ gives $0\le e<1$ for the specified bend.

For $m\ge1$, the Legendre energy $E=m(m+1)P_m^2+(1-x^2)(P_m')^2$ has derivative $2x(P_m')^2$. On $[0,1]$ this gives $E\le m(m+1)$. I verified by expansion that $(m+x^2)E-m(m+1)^2P_{m+1}^2=(m+1)(1-x^2)(mP_m+xP_m')^2$ using the raising formula. Thus $P_{m+1}^2\le(m+x^2)/(m+1)<1$ inside. The scaled derivative energy gives $D_j\le C_j$ on $[0,1]$. By parity the tilted even polynomial $F_n(c,x)$ is strictly below one for $|x|<1$. The same upper bound holds weakly for $F_{n-2}$, including $F_0=1$. Consequently $y[1-(1-e)F_n-eF_{n-2}]$ cannot vanish on either open horizontal side.

**Remaining condition.** For $0<u<1$, positivity of the block rate and $cC_n+d\le1$ give the required strict parameter bounds. At a common zero in the closed square, `vertical` gives $|s|<1$, then `no_horizontal` gives $|r|<1$. The assumed `InteriorNonvanishing` supplies exactly the last conjunct of `Exclusion`. Thus `via_interior` yields `OriginalOCAD.AtDegree` for $k\ge4$ and all $-1\le\theta\le1$ **conditional on** the nonzero residual of the divided-difference determinant at every interior common zero for $n=\lfloor k/2\rfloor$. This step proves no such nonvanishing and gives no unconditional resolution.

**Exposition.** The complete-square identity in the horizontal note explains strictness even at a stationary point. In Lemma 2, specify that the $3/4$ estimate bounds the sum of the displayed **weights** before multiplication by the kernel losses. In Lemma 4 keep $c\ge0$ explicit as in `tilted_strict`. The standing hypothesis $0<d<c$ already supplies it, but $cC_l<1$ alone would allow $F_4(-1)(0)=33/8$.

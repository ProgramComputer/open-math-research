# Independent review of interpolation at fixed scaled angles

Agent-assisted mathematical and readability review, 26 December 2026. **Pass** for Theorem 1 and Corollary 6 in [the interpolation argument](../analytic.md). No Lean or Rocq verification.

I checked the extension for each of the two fixed orders of [the projection](../../projection.md), and for the secular sum. The assumptions reviewed here are $C\ge256$, $0<A,B\le C/4$, $1/4\le t\le1$ and $1/4\le\delta\le6$. The samples must use the same $A,B,t,\delta$ and order. In particular this does not interpolate the root of the secular equation. The conclusion concerns absolute interpolation error. A uniform sign bound and control of the infinite tail are still needed.

## Legendre functions and the projection

I recomputed the integer values of the divided difference by expanding the difference of powers. The coefficient of index $k\ge1$ is

$$
Z_k=-\sum_{j=0}^{k-1}P_{k-1-j}P_j/(j+1).
$$

Its generating function satisfies the displayed differential equation with constant term $-1$ on the right. This gives exactly the shifted Legendre solution at the evaluation point. Holding the shift fixed when differentiating is essential. For instance $Z_1=-1$ at that point but $V(1)=x$, which gives the correct value on the constant via $D_0$. For the ordinary derivative, integration by parts gives $\mathbb E[\xi b^{k-1}]=\mathrm i w(k-1)\mathbb E[(1-\xi^2)b^{k-2}]$. This verifies the formula for $D(k)$ without any division by a small sine in its estimate.

For complex $N$, the argument of $N\phi^2$ is $-\arg N$. The sector bound therefore gives the claimed concavity of $\Re(N\log b_q)$ and the bound $|b^N|\le1$. On the segment from $b(\xi)$ to $a b(\xi')$ with parameter $h$, the scalar factor is $1-h+ha\ge1-h$. Thus $(1-h)^{-1/2}$ controls the possible singularity near the zero endpoint in the local holomorphy argument. The shifted value at index zero is used only as a fixed value. Every variable index entering $V$ has real part at least two. I checked the index ranges of both rows, both columns and the top entries separately.

## Denominators and size estimates

An independent way to bound the contour denominators uses $h=m+3/4$, $w_k=k+3/4$ and

$$
T_k(\alpha)=2(h-\sqrt\alpha\thinspace w_k)(h+\sqrt\alpha\thinspace w_k)+\delta-(1-\alpha)/8 .
$$

The real parts of the factors are at least $1/2$ and $C/4$. Thus $|T_k|\ge C/4-6>C/16$. This includes $k=m-1$. For $L^2$ the angle between $tr$ and $dv/N$ is less than $\pi/3+.044+.129<1.23$. The bisector estimate gives $|L^2|>.33(.872/4)^2>.01$. The bounds on $\sin(\phi)/\phi-1$ and $r-1$ follow by summing geometric majorants with respective first terms $1/24,1/8$ and ratios $1/80,1/48$.

I checked the constants in Lemmas 3 and 5 by substitution. In particular, $|z|\ge C^2/8-6$, $|d|\ge\delta$ and $|(z-t)/(z-1)|\le(1-9/C^2)^{-1}$. The derivative estimates cost at most $144C^2(1+y)^2\exp(y)$ for $D$ and $128C^2(1+y)^2\exp(y)$ for $V$. In the bound for $\gamma$ it is $V(N)$ that enters, so no lower bound on $|v|$ is needed. The coefficients of the bounds for $\beta,\gamma$ after division by $C^2$ are at most $100(8+8\cdot4\cdot200)$ and $100(32+8\cdot200)$ respectively. Both are below $10^6$.

The three costs in the tensor, divided by $C^9(1+y)^4\exp(2y)$, are at most $10^8,10^{17},10^{20}$. The mixed coefficient is bounded by $6\cdot3\cdot5\cdot16^2 C(1+y)$. These confirm (3) with room to spare. I also checked both leading terms and both ends of the secular sum. The first order uses $g(r)/r$ only in the specified places. At a common node the replacement is exact, and agreement away from the nodes between orders is unnecessary.

## Summation and interpolation

For real odd $N$ the rectangle encloses precisely the indices $1,\ldots,m-1$. At either half-integer endpoint $a$, the cotangent on $a+\mathrm i y$ equals $-\mathrm i\tanh(\pi y)$. With counterclockwise orientation the upper-right residual enters positively and the upper-left negatively in the bracket of (4). The lower sides have the opposite signs. Each constant part contributes half the segment integral. I obtain (4) with the stated orientation.

For complex $N$ the fixed parameter integrals are holomorphic. On the closed disk one can bound the integral of the vertical majorant by

$$
\int_0^\infty(1+y)^5\exp(-4y)\thinspace dy=643/512<2 .
$$

On a slightly larger disk one may relax $|\arg b|\le1/2$ to $|\arg b|<.51$ while retaining the concavity criterion. The two factors together then cost at most $\exp(2.04y)$ times a polynomial. This still permits locally uniform integration against the denominator in (4).

In Corollary 6 I use the unique interpolant of degree at most $2k-1$. On the contour, each paired factor of the nodal polynomial has modulus at least $R^2-(2j+1)^2$. At real $|x|\le1$ the corresponding upper bound is $(2j+1)^2$. Residues give the stated error. For centers spaced by $2H$ the sample sets share $2k-1$ points. With $H=\lfloor M/(8k)\rfloor$ and first center in $[M,M+1]$ of the prescribed parity, $O(k)$ centers cover the interval, so the number of distinct sampled orders is $O(k)$ as claimed.

The distinction between interpolating a test and interpolating the secular root is explained well. For clarity I recommend stating the degree bound on the interpolant explicitly and keeping the warning about sign tests with the sampling conclusion.

# Two obstructions to a disproof of Cui–Ding–Wu 3.2

Agent calculation for [#726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. Proposed lemmas, no formal verification. The definitions are in [the screening note](screen.md). No numerical root computations are needed.

Let $n=\lfloor k/2\rfloor$, exchange variables so $a=1+|\theta|$, $b=1-|\theta|$, and write $B=aX+bY$. Define

$$
\lambda=\max_{0\ne q\in\mathbb P^n} B(q^2)/C(q^2).
$$

A counterexample requires $B(p)>\lambda C(p)$. Both $C$ and $B$ are invariant under either coordinate reflection.

## 1. Box factors of the permitted degree cannot help

**Lemma.** For any product of a square $q^2$ with nonnegative integer powers of the four factors $1\pm x,1\pm y$, of total degree at most $k$, the inequality $B(p)\le\lambda C(p)$ holds. It extends by addition to the full degree-truncated box preordering, meaning each summand separately has degree at most $k$.

Absorb pairs of identical factors into $q^2$. If both $x$ factors occur, the vertical-edge term vanishes. For each fixed $x$ the remaining polynomial in $y$ is a nonnegative factor times $q(x,y)^2$ with at most one factor $1\pm y$, unless both edge terms vanish. With no remaining $y$ factor, apply the square bound to $q(x,\cdot)^2$ viewed as a polynomial constant in $x$, then integrate against $1-x^2$. This bounds the horizontal contribution alone because the vertical contribution is nonnegative. The same argument works when both $y$ factors occur instead.

For one factor $1+x$, split $q=q_0+q_1$ by total degree parity, taking $q_0$ of parity $n$, so $\deg q_1\le n-1$. Averaging $(1+x)q^2$ under simultaneous sign reversal gives

$$
(q_0+xq_1)^2+(1-x^2)q_1^2.
$$

The first square has degree at most $2n$. The second term is covered by the slice argument. For $(1-x^2)(1+y)q^2$, the same parity identity in $y$ gives a term covered by the slice argument and one vanishing on every edge. Finally, if both $1+x$ and $1+y$ occur and neither opposite factor occurs, then $\deg q\le n-1$. Use $2(1+y)=(1+y)^2+(1-y^2)$ and the cases already proved. The new terms have degree at most $2n+1$ and the argument depends only on $n$. Reflections give all other signs.

This does not apply to arbitrary high-degree positive representations whose leading terms cancel.

## 2. One negative coefficient after averaging cannot help

**Lemma.** Average a nonnegative $p\in\mathbb P^k$ over the four independent sign changes and write the result as $f(u,v)$ with $u=x^2$, $v=y^2$. If $f$ has at most one strictly negative monomial coefficient, then

$$
B(p)\le(ac+b)C(p)\le\lambda C(p),\qquad c=(n+1)(n+2)/2 .
$$

Thus even sums of such nonnegative terms, including nonnegative circuit polynomials, fail to separate. The bound only uses nonnegativity on the box. For the second inequality take $q(x)=\sum_{0\le i\le n,\ i\equiv n\pmod 2}(2i+1)P_i(x)$ with the standard Legendre polynomials $P_i(1)=1$. The sum of its displayed coefficients is $c$. Orthogonality gives $C(q^2)=Y(q^2)=c$ and $X(q^2)=c^2$.

For the first inequality, divide by $a$ and put $t=b/a$. The moments of $(c+t)C-X-tY$ at $u^i v^j$, for $i+j\le n$, are

$$
\mu_t(i,j)=\frac{c-1-2i-2tj}{(2i+1)(2j+1)}.
$$

It suffices by linearity to prove the claim separately at $t=0$ and $t=1$. All moments are nonnegative. If the exceptional coefficient is at $(i,j)$ and the moment there is zero, there is nothing to prove. Otherwise it suffices to choose $p_1,p_2\in(0,1]$ with

$$
\mu_t(r,s)\ge\mu_t(i,j) p_1^{r-i}p_2^{s-j}\qquad(r+s\le n).
$$

Indeed the inequality is exact at the only negative coefficient, and the resulting lower bound on the residual is a positive multiple of $f(p_1,p_2)\ge0$. The cases $n=0,1$ follow directly from the square bound or from the fact that a nonnegative affine polynomial on the unit square is a nonnegative combination of $1,u,v,1-u,1-v$. For $n=1$ their residuals are nonnegative by the displayed moment formula.

**Axes and boundary.** Assume $n\ge2$. The sequence $g_i=(c-2i-1)/(2i+1)$ is positive, decreasing and log-convex on the integer interval $[0,n]$. Indeed for $z=2i+1$,

$$
g_{i-1}g_{i+1}-g_i^2=\frac{4c(c-2z)}{z^2(z^2-4)}\ge0
$$

at interior indices since $c-(4n-2)=(n-2)(n-3)/2$. Consecutive ratios therefore give supporting exponentials with base in $(0,1]$. The same holds for $1/(2j+1)$. This proves the $t=0$ case by products. At $t=1$ a contact index on an axis uses the same $g_i$ support on the axis and a sufficiently small positive base in the other direction, possible because the remaining set is finite and all moments are positive. For $i+j=n$ use supports of $1/(2i+1)$ and $1/(2j+1)$ since the numerator is minimal on this boundary.

**Interior at $t=1$.** Let $i,j\ge1$, $i+j<n$, so $n\ge3$. Put $z=(2i+1,2j+1)$, $z'=(2r+1,2s+1)$, $D=c+1-z_1-z_2$, $D'=c+1-z_1^{\prime}-z_2^{\prime}$. Let $\Delta=D-D^{\prime}$, $w_\ell=(z_\ell^{\prime}-z_\ell)/z_\ell$ and $h(w)=w-\log(1+w)$. The choices $p_\ell=\exp(-2/z_\ell-2/D)$ work precisely when

$$
h(w_1)+h(w_2)\ge h(-\Delta/D).
$$

This follows by taking logs. The useful estimates, obtained by integrating $h'(w)=w/(1+w)$, are

$$
\frac{w^2}{2(1+w)}\le h(w)\le\frac{w^2}{2}\quad(w\ge0),\qquad
\frac{w^2}2\le h(-w)\le\frac{w^2}{2(1-w)}\quad(0\le w<1).
$$

We have $D^{\prime}\ge n(n-1)/2\ge2n-3$, $D\ge2n-1$, and $z_1+z_2\le2n$ with each $z_\ell\ge3$.

- If $\Delta\le0$, ignore nonnegative increments on the left. Weighted Cauchy gives a lower bound $\Delta^2/(2\sum z_\ell^2)$, at least $\Delta^2/(2D^2)$ because $\sum z_\ell^2\le(2n-3)^2+9\le(2n-1)^2$.
- If $\Delta>0$ and only coordinate $\ell$ increases, it increases by at least $\Delta$. The left side is at least $h(\Delta/z_\ell)\ge\Delta^2/[2z_\ell(z_\ell+\Delta)]$. Since $z_\ell\le2n-3\le D^{\prime}$, this is at least $\Delta^2/(2D'D)$, which bounds the right side.
- If both increase then $\Delta\ge4$ by the lattice spacing. The left side is at least $\Delta^2/(2\sum z_\ell z_\ell^{\prime})$ by weighted Cauchy. Now $\max z_\ell\le 2n-5$ as $\sum z_\ell\le2n-2$. Thus $\sum z_\ell z_\ell^{\prime}\le(2n-5)(2n+2)\le(2n-3)(2n+1)\le D'D$, which suffices.

The proof is uniform. As a separate low-degree check, run `python3 verify_supports.py`. It tests seven rational supports by exact fractions, covering all interior indices up to exchange at $2\le n\le5$. Expected output ends with `PASS 7 supports and 124 inequalities`.

## Reassessment

Both proposed short searches are exhausted by these lemmas. A separating polynomial must escape both cones and their sum. Higher-degree extensions of the moment matrix constrained by the zero set remain viable. Positivity of the original square and localizing matrices alone has not been shown sufficient.

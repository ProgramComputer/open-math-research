# A finite two-projection certificate for even half-degrees

Partial result on [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex, 26 December 2026. [Independent agent-assisted review](review/README.md) passed under the stated arithmetic assumptions. No Lean or Rocq verification.

**Theorem 1.** Assume the arithmetic conditions in Section 6. In the ordinary total-degree space of [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), a square attains the infimum for every directional weight $-1\le\theta\le1$ and both total degrees $k=2n,2n+1$ whenever $n=2m$ is even and $32\le n\le254$.

We use the [continuation argument](../../path.md) and the [effective modification](../../effective-even/horizontal.md). It is enough to rule out a simultaneous zero of the two node equations and the residual determinant at every $0<t<1$, where $t=(1-|\theta|)/(1+|\theta|)$. The axes are covered by the [horizontal](../../effective-even/finite.md) and [vertical](../../effective-even/vertical-finite.md) proofs. Reflection gives the open square $0<s,r<1$ for the remaining test. As in the [earlier finite argument](../../even-interior/interior.md), continuation then gives a positive rule in the interior of the parameter interval and a nonnegative one at the limit. The square maximizing the boundary quotient attains the reciprocal bound in [Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16). Reflection averaging covers the extra odd degree.

Two expressions for the same determinant condition behave very differently away from the nodes. We average them with weights that favor the direction with larger sine, then add a multiple of a node equation to correct the behavior near $r=0$. This gives a single rational test on a rectangle. The remaining challenge is a narrow range of weights near $t=1$. We use the distance from the **second** spectral endpoint to parametrize the problem. A complex half-plane estimate then keeps the spectral root on one holomorphic branch. The [odd full-square argument](../../odd-exchange/full-square/sign.md) supplies the difference interpolation in the parameter. A variable spatial grid takes account of the rational denominators.

## 1. Restricting the rectangle

Let $N=n+1$, $C_i=(2i+1)(i+1)$, $M=C_m$, $K_0=2N-1$, $z=M+\delta$ the optimal square level and $d=z-tM$. Use $u=\sqrt{1-s^2},v=\sqrt{1-r^2}$, the Legendre polynomials $P_i$ and $D_{2i}=P_{2i+1}'$. Throughout the proof $q$ denotes a **scalar parameter**, distinct from the maximizing polynomial of the continuation proof.

**Lemma 2.** For the indicated orders $5<\delta(1)<6$, $t\le\delta(t)\le6t$ for $0<t\le1$, and $Nv>1$ at a common node.

**Proof.** The rational checks in [audit.py](audit.py) substitute at $t=1$ in the [secular equation](../../even-interior/interior.md#spectral-level), which is strictly decreasing in $\delta$. The lower bound $\delta(t)\ge t$ follows by testing the top univariate square. Convexity of the maximum of affine functions and $\delta(0)=0$ give the upper bound.

If $Nv\le1$ and $Nu\le2$, all $P_j$ through $N-1$ are positive in both coordinates. Indeed $|P_j'|\le j(j+1)/2$ by the Legendre expansion, and

$$
\frac{2(1-1/N)}{1+\sqrt{1-4/N^2}}<1.
$$

The [first expansion of the node polynomial](../../even-axis/localize.md#2-two-expansions-of-the-kernel) has positive terms, as in [the angle restriction](../sharpen/small.md). If $Nv\le1$ and $Nu>2$, then $P_j(r)>.74$ through $N$, so $D_n(r)\ge.74 M$. In contrast the [energy estimate (3)](../sharpen/mixed.md#1-transfer-and-derivative-estimates) gives $|D_n(s)|/M\le1.82/(Nu)^{3/2}<.644$.

Use the notation of [the matrix identity](../../even-axis/matrix.md). Write $\zeta=K_0+\delta$, $a=1/z$, $b=t/z$, $h=5(1-3b)/2$ and take $e,K$ from the effective modification. Then $e\zeta K<10$ by its formula, $K\ge4$ and $0\le1-ehv^2\le1$. At a common node

$$
tD_n(r)+dP_N(r)/r=f(s)
=(1-ehv^2)(D_n(s)+\delta P_n(s))
+e(1-hv^2)\zeta(P_{n-2}(s)-P_n(s)).
$$

The left side is at least $.74 M$. The right side has modulus at most $.644 M+6+5$, since $v\le1/N$. This proves the claim. $\square$

## 2. A common test on the rectangle

We spell out the test for independent implementations. Use the [projection identity](../projection.md), with its choice of vertical functional on the full interval $0<t\le1$. Its algebraic proof uses the Wronskian and positive denominators only. Although the first derivation there used $t\ge1/4$, all identities hold for this functional at every positive $t$.

Put $p=P_N(s)$, $L^2=t^2r^2+d^2v^2/N^2$, $\rho=\delta(z-t)/(d(z-1))$ and define

$$
\begin{aligned}
\beta&=(trP_N(r)-dv^2D_n(r)/N^2)/L^2,\qquad
J_N=(tr^2/L^2,rdv/(NL^2)),\\
\lambda&=1-ehv^2,\quad E=e\zeta K(1-hv^2),\quad
E'=e\zeta K\left(1-\frac{2hv^2}{3(1-b)}\right),\\
X_0&=1+\delta u^2/N,\quad
X=\lambda X_0+(s^2-n/K_0)u^2 E/N,\qquad
M_f=\lambda\delta-u^2 E .
\end{aligned}
$$

Here the prime on $E'$ labels a coefficient. The [two-state recurrence](../transfer.md) at a coordinate $x$ with sine $w$ sends $(h_l,q_l)$ to

$$
(h_{l-1},q_{l-1})=
\left(xh_l-wq_l,\frac{l-1}{l}(wh_l+xq_l)\right).
$$

Given the state at $N$, write $D_i^\flat=h_{2i+1}$ and
$W_i^\flat(\alpha)=w q_{2i}/(2i)+\alpha h_{2i+1}/(z-\alpha C_i)$ for $1\le i<m$. We use $D_0^\flat=h_1$ as well. The derivative-state definition also covers $i=m$. Only mixed indices occur in the column terms. Use the following labels for the transfers.

| Label | Coordinate | Terminal state | Parameter $\alpha$ |
| --- | --- | --- | --- |
| $H$ | $s$ | $(1,0)$ | $1$ |
| $J$ | $r$ | $J_N$ | $t$ |
| $U$ | $s$ | $p(-s M_f,XN/u)$ | $1$ |
| $V$ | $r$ | $\beta(-d,trN/v)$ | $t$ |

At $u=0$ use the continuous values of $W_i^U$. For the transfer starting at $(0,1)$, every $h_l$ contains the factor $u$, and $w=u$ in the first term of $W_i^\flat$. Thus division by $u$ is exact before evaluation.

For $1\le i<m$ put $j=m-i$ and

$$
a_i(\alpha,\alpha')=\frac{\delta(z-t)(4j+1)}
{(z-\alpha' C_i)(z-\alpha C_{j-1})}.
$$

Set $Z=(1-b)sp(\delta-u^2 E')-\rho d D_0^H$,
$B=\rho Xtr^2/L^2+\beta Z$ and

$$
\begin{aligned}
Y_1={}& B+1-sp M_f D_0^J\\
&+\frac{\rho d}{d+K_0t}\left[
D_0^H\beta(d+K_0(tr^2-dv^2/N))-X D_{m-1}^J\right]\\
&+\sum_i a_i(t,1)\left[D_i^H W_j^V +X D_{2i}(s) W_j^J\right],\\
Y_2={}&B+\frac{K_0 X_0}{\zeta}+spu^2 E D_0^J\\
&+\sum_i a_i(1,t)\left[D_i^J W_j^U+D_{2i}(r)W_j^H\right].
\end{aligned}
$$

**Lemma 3.** At any interior triple both $Y_1,Y_2$ vanish.

**Proof.** These are the two orders of Lemma 2 and (4) of the projection identity. The order convention there selects which expression to estimate. No order restriction enters their derivation. For the first order insert $g(r)/r=tD_n(r)+dP_N(r)/r$ for the common value $F$. The state for evaluation minus $FJ$ gives

$$
D_{n-2}(r)-F D_{m-1}^J=-\beta(d+K_0(tr^2-dv^2/N)).
$$

Indeed two backward steps applied to $(h_N,q_N)$ give $h_{N-2}=(1-K_0v^2/N)h_N-(K_0/N)rvq_N$. For the second order use $F=f(s)=X D_n(s)+sp M_f$ and [the leading identity (2)](../heads.md#1-estimates-for-the-second-order). The two orders have the same contribution $B$ by the formula for $H(1)=D_0^H$. $\square$

Put $q=d/t=z/t-M$, $A=N^2u^2$, $C=N^2v^2$ and

$$
T=\frac{u^2 Z d v^2}{N^2 L^2(t+d)}
\left(tD_n(r)+d\frac{P_N(r)}r-XD_n(s)-sp M_f\right).
$$

The quotient $P_N(r)/r$ is a polynomial because $N$ is odd. Our test is

$$
Y=\frac{(A+2)Y_1+(C+2)Y_2+(4+A+C)T}
{(24+A+C)(1+5/q)}.
\tag{1}
$$

The bracket in $T$ vanishes at a common node. Thus every triple forces $Y=0$. The design of $T$ is meant to control the variation near $r=0$, where the multiplier of $Z$ in $B$ can be large. The extra 20 units in the denominator reduce the peak near the opposite corner. The constants are fixed for the whole certificate. We will prove strict positivity on the larger domain $0\le s\le1$, $0\le r\le\sqrt{1-1/N^2}$, using only the explicit formulas off the nodes.

## 3. A spectral parameter with a uniform complex extension

**Lemma 4.** On the real path $q\ge q_0$, where $q_0$ is the number recorded for the order, between $5$ and $5.6$. On $\Re q\ge4.9$ the relevant $\delta$ extends holomorphically with $\Re\delta>0$ and $|\delta|<8$.

**Proof.** For any nonzero square both directional quotients are nonnegative. Thus $z/t$ is nonincreasing and $q\ge\delta(1)$. The checker selects a tenth strictly below $\delta(1)$ and [audit.py](audit.py) checks this independently.

Write $x$ for a trial $\delta$, $z=M+x$ and

$$
S(x,q)=\frac{M}{q(z-1)}+
\sum_{i=1}^{m-1}\frac{z(4i+1) C_{m-i}}
{(z-C_i)(z-C_{i-1})(M+q-C_{m-i})}.
$$

With $t=z/(M+q)$ the secular equation becomes

$$
x(K_0+x)(M+q-1)(1-S(x,q))=K_0 z.
\tag{2}
$$

For $\Re x\ge0$, $|z/(z-C_i)|\le M/(M-C_i)$. Also $|(M+q-1)/(M+q-C_j)|$ is maximized at $q=4.9$ for $C_j\ge1$, by adding $(C_j-1)/(M+q-C_j)$ to 1. The analogous bound holds for $(M+q-1)/q$. Thus

$$
|(M+q-1)S(x,q)|\le (M+3.9)S(0,4.9)<.865(M+3.9).
$$

The finite upper bound is checked with rational numbers for every order. In particular $D=(M+q-1)(1-S(x,q))$ has real part greater than $.135(M+3.9)$. On the semicircle $|x|=8$, $\Re x\ge0$, equation (2) would give

$$
8\le (M+8)/(.135(M+3.9))<8.
$$

On the diameter $x=\mathrm i y$, $y\ne0$, the real part of $K_0 z/(x(K_0+x))$ equals $(K_0-M)K_0/(K_0^2+y^2)<0$. Zero itself is excluded. These exclusions persist on replacing $D$ by any convex combination of $D$ and $M$. For $D=M$ the quadratic has one positive and one negative root, the positive one below 8 by substitution. The argument principle gives one root with multiplicity in the right half-disk, for each $q$. Simplicity and uniqueness give the holomorphic branch. On the actual path the root lies in this half-disk by Lemma 2. $\square$

We also need a chart reaching $t=0$. Let $w=M/(M+q)$. For $|w|\le1/5$ replace $1/q$ by $w/(M(1-w))$ and $1/(M+q-C_j)$ by $w/(M-w C_j)$. The equation is now

$$
x(K_0+x)(M-w)(1-S)=w K_0 z .
\tag{3}
$$

On $|x|\le1$, the first summand in $S$ is at most $1/(4(M-2))$. For the interior terms compare with $S(0,4.9)$. The ratio for the last denominator is at most $(M+4.9)/(4M)$, and the product of the remaining factors is at most $(1+1/M)(K_0/(K_0-1))^2$. Thus $|S|<.24$. On $|x|=1$ the left side has modulus at least $(K_0-1)(M-.2)\cdot.76$, strictly larger than the right side. Rouché gives a simple root inside the disk and hence a holomorphic branch, including $x=0$ at $w=0$. For positive real $w$ this root is real by conjugation and positive by (3), so it agrees with Lemma 4 on the overlap.

For both charts the real checker solves in $h_0=\delta/t$ with $z=M/(1-w h_0/M)$ and $t=wz/M$. The two sign checks of `spectral` enclose the desired branch. In detail for $0<w\le1$ used in the grids, each endpoint satisfies $0<h_0<11$ and $x=t h_0$ increases with $h_0$. In (2) the expression $S+K_0 z/(x(K_0+x)(M+q-1))$ decreases strictly with real positive $x$ by the displayed fractions. It equals 1 at the branch. At $w=0$ the limit equation is $1/h_0=1$.

## 4. Bounding the parameter interpolation error

Use two angle variables in turn. The integer $l$ in the first chart is the first integer from 10 through 16 for which the exponential lower check in `run` passes. It satisfies $e^l>110M$.

| Chart | Parameter for $0\le\omega\le\pi$ | Complex strip $\lvert\Im\omega\rvert\le\sigma$ | Fourier degree $d_\omega$ | Subintervals $g$ |
| --- | --- | --- | --- | --- |
| L | $q=q_0-.1+.1\exp(l(1-\cos\omega)/2)$ | $2.6/l$ | $21l$ | $30l$ |
| S | $w=(1+\cos\omega)/24$ | $1.9$ | $29$ | $42$ |

The ranges overlap since the second one starts at $q=11M$. On the first strip the absolute value of the imaginary part of the exponent is at most $(l/2)\sinh(2.6/l)<1.32$. Hence $\Re q\ge4.9$ and $|\arg q|<1.32$. On the second strip $|w|\le(1+\cosh(1.9))/24<.2$. Thus Lemma 4 and its second chart apply.

**Lemma 5.** Throughout these strips, for the real spatial rectangle of (1), the function $Y$ is holomorphic in $\omega$ and $|Y|<10^{15}$.

**Proof.** All claims here concern only $33\le N\le255$. Write $t=zw/M$ and $d=z(1-w)$ in both charts. In L we have $|z|\ge M$, $|t|\le1.02$, $4.8<|d|\le M+8$ since $|q/(M+q)|$ lies between $4.9/(M+4.9)$ and 1. In S we have $|z|\ge M-1$, $|t|\le.21$ and $.79 M<|d|<1.21M$. In either chart $|1/(1+5/q)|<2$. Put

$$
D^2=|tr|^2+|dv/N|^2 .
$$

In L, projection onto the bisector of the two phases gives $|L^2|\ge .24 D^2$, since the phases differ by at most $2.64$ and $\cos(1.32)>.24$. In S the second summand in $D^2$ has square root at least $.79 M/N^2>.395$, while $|tr|\le.21$, so the same bound holds by subtraction. In both cases $D\ge4/N$. Indeed for $|t|\ge1/2$ use $r^2+v^2=1$ and the bound on $d$. Otherwise $|d|\ge M/2-1$ and $v\ge1/N$. The normalized Legendre vector $(P_N(r),vD_n(r)/N)$ has norm at most one by the forward rotation and contraction. Hence $|\beta|\le5/D\le320$ and $|J_N|\le5r/D\le25$, using the same split on $|t|$.

For $i<m$ we have $|z-C_i|,|z-tC_i|\ge .98(M-C_i)$. For the second gap in L use $|1-C_i/(M+q)|\ge1-C_i/M$. In S both estimates follow by subtraction. In particular $|a_i(\alpha,\alpha')|<30$ since $M-C_i\ge j N$, $M-C_{j-1}\ge(i+1)N$ and $4j+1\le5j$. The other scalar bounds used below follow from (1) of [the effective bend](../../effective-even/horizontal.md) by substitution:

$$
|\rho d|<9,\quad |d/(d+K_0t)|\le2,\quad
|e\zeta K|<13,\quad |E|<21,\quad |E'|<14,\quad
|\lambda|<1.14,\quad |X|\le2,\quad |M_f|<32.
$$

For the second bound use $q/(q+K_0)$ in L. For $E,E'$ the multipliers are affine in $v^2$ so it suffices to use its endpoints.

All backward transfers contract for real coordinates. For $1\le i<m$ the modulus of $W_i^\flat$ is at most the norm of the terminal state by the gap estimates. Thus $|W_j^V|\le 5N/v<4\cdot10^5$. In $W_j^U$ the only division by $u$ uses the transfer from $(0,1)$. There $|h_l/u|\le N-l$ by the recurrence, so $|W_j^U|\le32+2N<600$. Also $|P_N(r)/r|\le N$, by the three-term recurrence at odd indices starting at $P_1(r)/r=1$. We have $|D_{2i}|\le M$ and $|Z|\le40$. The factor $|d v^2/(N^2 L^2)|$ in $T$ is at most $5/|d|$ and $|t+d|\ge |d|-1.02$. Hence $|T|<10^9$ by bounding the bracket by $4M+32+N|d|$. The mixed sums in either order cost at most

$$
127\cdot30\big(4\cdot10^5+2M\cdot25+600\cdot25+M\big)<10^{10}.
$$

The remaining terms in each $Y_i$ cost less than $10^{10}$, even using $|\beta|\le320$ directly. All denominators have been bounded away from zero, with $1/q$ continued by $w/(M(1-w))$ at $w=0$. This proves the bound and holomorphy. $\square$

The two real functions of $\omega$ are even and periodic. Shift the Fourier contour to the corresponding strip boundary for each nonzero frequency. Truncation after $d_\omega$ leaves a uniform error bounded by

$$
2\cdot10^{15}\frac{\exp(-d_\omega\sigma)}{\exp(\sigma)-1}<10^{-6}.
$$

For L use $l\le16$. For S the exponent in the numerator is $-55.1$.

## 5. From the finite grid to positivity

**Lemma 6.** The bounds recorded by the checker imply $Y>0$ on the rectangle for both parameter charts.

**Proof.** Fix a spatial grid point. By Lemma 5 the truncated function $Q$ is a real trigonometric polynomial of degree at most $d_\omega$. Use the [one-dimensional interpolation lemma](../../odd-exchange/full-square/sign.md#31-a-one-dimensional-interpolation-lemma), with $g\ge1.4d_\omega$. For samples at $j\pi/g$ reflect the data evenly at both ends. Define the difference by

$$
4(DY)_j=2Y_j-Y_{j-1}-Y_{j+1}.
$$

The terms through the first difference are bounded below by the minimum over samples of $Q_j+\min(0,2(DQ)_j/3)$ and above by the maximum with the positive part. The remaining terms cost at most $3.15\max_j|(D^2 Q)_j|$ by (5) there. Take extrema over all spatial grid points as well.

For the computed samples the code records these two bounds `low`, `high`, and `fourth` for the maximum absolute second application of $D$. Put

$$
c=3.15\cdot\text{fourth}+6(\text{err}+.00001).
$$

Here `err` bounds the sample errors. Since $D$ has norm one, the value and first correction propagate errors by at most $5/3$ and the fourth differences by at most 1. Allow also the Fourier error in each sample and once after interpolation. Thus every parameter has all spatial grid values between $l_0=\text{low}-c$ and $l_1=\text{high}+c$, with the rounding allowance in Section 6.

Now take $s=\cos\alpha$, $r=\sqrt{1-N^{-2}}\cos\eta$. The test is even in both cosines. After multiplication by the two spatial denominators $24+A+C$ and $L^2$, its separate trigonometric degrees in $\alpha,\eta$ are at most $2N+18$.

* Each backward transfer from a coordinate unit vector to index $l$ uses at most $N-l$ sine or cosine factors. Starting from $(1,0)$ the first entry has even sine parity and the second odd. Starting from $(0,1)$ these parities reverse. At odd indices the first entry in the former case is even in the cosine, in the latter odd. Thus from the first starting vector $D_i^\flat,W_i^\flat$ are even polynomials in the cosine. From the second, after removal of one sine, they are odd polynomials. Multiplication by the terminal coefficients restores even parity. Every remaining sine can be eliminated by its square, even for the rescaled second coordinate.
* The separate degrees of $X$ are at most $4,2$, those of $M_f$ at most $2,2$, and those of $Z$ at most $N+3,2$. Thus $T L^2$ costs at most $2N+9,N+5$. For the mixed sums the two transfer factors involve different coordinates. After clearing $L^2$, the vertical state for $J$ has degree two and that for $V$ costs at most $N+2$ besides division by a sine. The horizontal state for $U$ costs at most $N+4,2$. Hence each mixed term after clearing has both degrees at most $2N+6$. The leading terms in $Y_1,Y_2$ after clearing have degrees at most $N+7$ in each coordinate. The blending weights add two. The vertical degree count includes the factor $\beta$ in $V$.

Use [the phase proof of Lemma 3](../../even-interior/interior.md#3-sampling-with-positive-denominators) in each spatial angle $\phi$ separately. It applies also after subtracting any constant. The phase derivative is bounded above by $2N+18$ plus a contribution from each nonconstant denominator $A_0\cos^2\phi+B_0\sin^2\phi$ equal to

$$
\frac{2\sqrt{A_0B_0}}{A_0\cos^2\phi+B_0\sin^2\phi}.
$$

In either angle the first denominator has $1\le B_0/A_0\le 1+N^2/24$, so its contribution is at most $N/2$. In $\eta$ only, the other denominator has coefficients proportional to $1-1/N^2+q^2/N^4$ and $q^2/N^2$, respectively, with the continuous interpretation at $w=0$. Thus $\sqrt{B_0/A_0}\le N$ and $\sqrt{A_0/B_0}\le N/4$ by $q\ge5$. On the first sector nearest 0 its contribution is at most $2N$, and on the last sector nearest $\pi/2$ at most $N/2$. In the direction where the denominator is larger at that endpoint, the contribution there and up to angle $\pi/48$ from it is at most $2/\cos^2(\pi/48)$.

The checker divides the quadrant into 24 equal sectors, numbered $j=0,\ldots,23$. For inner sectors put $d_j=\min(j,23-j)$. The arithmetic-geometric mean bound on each contribution gives at most $1/(\sin\phi\cos\phi)\le24/d_j$ by the chord bound for sine. With the above upper bounds rounded up, let `freq` be the resulting bound on the phase derivative in the sector. The code splits that sector into $\lceil.108\cdot\text{freq}\rceil$ equal subintervals. Each point lies within phase distance $\pi/(96\cdot.108)<.304$ of a grid point. Even reflection covers the circle.

Apply the phase inequality to $Y-(l_0+l_1)/2$ first with one coordinate fixed and then in the other. Its global absolute maximum is bounded by $(l_1-l_0)/(2\cos^2(.304))$. Since $\cos^2(.304)>.91$ and $l_0>.05l_1$ by the checker, this maximum is less than $(l_0+l_1)/2$, as required. $\square$

## 6. Arithmetic assumptions and implementation

We assume IEEE binary64 round to nearest, ties to even, gradual underflow, correctly rounded basic operations including square root, no reassociation and no implicit contraction. For `cblas_dgemm` we assume the ordinary componentwise dot-product error bound with factor $10^{-13}$ on the sum of absolute products and absolute padding $10^{-240}$. This allows conventional summation and fused multiply-adds for at most 126 products. We explicitly assume this interface contract, since an optimized vendor routine need not give its summation order. The [plain alternative](plain.py) generates an implementation with direct scalar summation.

### 6.1 Scalar enclosures and states

The class `Ball` stores a midpoint and an absolute radius. It uses the sum, product and quotient rules from the [odd finite calculation](../../odd-exchange/full-square/sign.md#41-spectral-root-and-angle-states) with the same rounding padding. For square root use input radius divided by the rounded square root, since the true sum of square roots is strictly larger than this divisor when the input midpoint exceeds twice the radius. Midpoints and radii are guarded below $10^{36}$ in modulus. Division requires a positive denominator midpoint above $10^{-15}$ and above twice its radius. Even with this lower threshold, the rounding allowance covers the bounded number of operations. In particular $b-r\ge b/2$ in division, so the subtraction is well conditioned. An absolute underflow loss below $10^{-307}$ in a radius formula, multiplied by $10^{36}$ and divided by $5\cdot10^{-16}$, would exceed the additive padding. The actual division formula does **not** perform both of these amplifications on an intermediate underflow. A lost product in the numerator is divided by at least $5\cdot10^{-16}$, giving loss below $2\cdot10^{-292}$. A rounding loss in the midpoint quotient used in the radius is multiplied by $r/(b-r)<1$. In the product rule a loss in $|b|+r_b$ can be multiplied by a large radius, but the sum of two nonnegative representable numbers is exact if subnormal. All other such losses precede only bounded additions and padding. The relative slack $10^{-12}$ covers the fewer than 20 roundings in a single enclosure formula.

The cosine series has degree 30 on $[0,\pi/2]$. The exponential series has degree 110 on $[0,18]$, where $e^{18}18^{111}/111!<10^{-24}$. Both use explicit remainder radii. Spectral bisection only selects a test interval. The final two signs are tested with balls, and the additional $.15$ times the selected radius covers the last bisection half-width $9.75\cdot2^{-45}$ and the endpoint roundings.

In `Axis`, the sine and cosine errors are checked to be at most $2\cdot10^{-14}$. For each coordinate the forward state $(P_k,wP_k'/k)$ starts at $(1,0)$ at degree zero. Its forward step first shrinks the second entry by $k/(k+1)$, then rotates. Both backward fundamental states rotate before shrinking. Each exact map is a contraction. On inputs of norm at most 1.01 the perturbation from the two trigonometric errors is below $4\cdot10^{-14}$. Fewer than 16 arithmetic operations on entries bounded by 2 add less than $10^{-14}$ in norm. The code uses $8\cdot10^{-14}N$ as an absolute enclosure at every index, which by induction also preserves the norm hypothesis. It accumulates $D_{2i}$ by the even Legendre expansion. For $P_N(r)/r$ it divides the odd-index three-term recurrence by $r$, and for the horizontal state from $(0,1)$ it computes $h_{k-1}/u=s(h_k/u)-q_k$ in balls. Neither recurrence needs division by a coordinate.

### 6.2 Spatial products and final errors

Each `Product` forms a sum of products of two univariate tables, each generated in balls. In order, `F` and `G` store the two mixed sums for $Y_1$ before multiplication of the latter by $X$. The other three matrices store

$$
\sum_i a_i(1,t)W_j^H D_{2i}(r),\qquad
\sum_i a_i(1,t)(Np/u)W_j^{(0,1)}D_i^J,\qquad
\sum_i a_i(1,t)W_j^H D_i^J,
$$

where $(0,1)$ denotes the second horizontal transfer. The multipliers are $1,X,-spM_f$. For each summation index the code bounds the absolute midpoints and radii separately, using the maxima over the univariate grids. Their positive dot product bounds the entry errors by the radius of the result, enlarged by the assumed floating summation error. Each addition of nonnegative majorants also dominates the absolute rounded signed sum for the same parenthesization. A different summation order in the library can change that last assertion for the midpoints of the five matrices. We account for this below.

The common real factor $W=1/(1+5/q)$ lies in $[0,1]$. The code uses the three weights obtained by multiplying $W$ by $(4+A+C)/(24+A+C)$, $(2+A)/(24+A+C)$ and $(2+C)/(24+A+C)$. To bound their errors, write $x=Nu$, $y=Nv$, $D=24+x^2+y^2$. For $g=(2+x^2)/D$,

$$
|\nabla g|^2=
4\left(\frac{g(1-g)}D-\frac{2(1-g)^2+22g^2}{D^2}\right)
\le\frac{g^2(1-g)^2}{2(1-g)^2+22g^2}.
$$

Maximizing in $g$ by differentiation gives $|\nabla g|\le(2^{1/3}+22^{1/3})^{-3/2}<.123$. The exchanged bound is identical. For $1-20/D$ the maximum gradient norm is $40\sqrt8/32^2<.111$. Thus the sine input errors cost at most $.123\sqrt2\cdot255\cdot2\cdot10^{-14}<9\cdot10^{-13}$. The ordinary positive squarings, sums and scaling of the weights contribute less than $10^{-14}$ in absolute value. This proves the bound used in `cap`.

For the remaining scalar expression `Routine`, `Cap` uses positive quantities and changes subtractions to additions. Each of its three matrix-containing contributions is **linear** in the five matrix entries with no product between them. Thus using the positive ordinary-dot midpoint as the cap changes none of the input error bounds, provided the subsequent roundoff is included. More precisely all midpoint magnitudes after a matrix evaluation are at most $1+10^{-11}$ times their positive caps plus $10^{-200}$. This follows from the library bound, the at most 126 additions in each positive sum and fewer than 50 further operations, each with unit roundoff below $1.12\cdot10^{-16}$. The additive allowance follows since there is only one matrix factor and its multipliers have magnitude below $10^4$ by Lemma 5. Hence the radius formulas using the cap midpoints still cover the signed operations with at most this relative enlargement on their propagated errors. The final `err` is below $.001$ by assertion. The resulting extra cost is below $10^{-12}$, absorbed in the allowance in Lemma 6.

Only the last five slices are needed for reflection in `Sweep`. Every value is checked to have magnitude below 10. The subsequent difference computations and comparisons involve fewer than 60 operations per expression on values below 200, so rounding costs less than $10^{-9}$. The tail allowance and coefficient $6>5/3+3.15$ in Lemma 6 cover these costs. The final test requires an additional margin above $.0001$.

## 7. Reproduction

Use a C++20 compiler and Python 3.10 or newer with assertions enabled. I used Apple Clang 21.0.0 and Python 3.13.5. The first build uses Accelerate on macOS. The second uses ordered scalar products and requires no matrix library. Keep the source and scripts together.

```sh
export VECLIB_MAXIMUM_THREADS=1
clang++ -std=c++20 -O3 -DACCELERATE_NEW_LAPACK -ffp-contract=off -framework Accelerate even.cpp -o even
./even 16 127 > results.txt
python3 -B audit.py results.txt
python3 -B review/bounds.py results.txt
```

To remove the library assumption run the following.

```sh
python3 -B plain.py > plain.cpp
clang++ -std=c++20 -O3 -ffp-contract=off plain.cpp -o plain
./plain 16 127 > scalar.txt
python3 -B audit.py scalar.txt
python3 -B review/bounds.py scalar.txt
```

The two arguments are the first and last orders $m$, both inclusive. For checkpointing I ran one order at a time, using the same value twice and concatenating the logs in increasing order. Each order must produce one L line followed by one S line. Do not skip an order. The checker [audit.py](audit.py) verifies coverage and recomputes the scalar inequalities with rational bounds. The [review checker](review/bounds.py) uses a separate rational calculation and enlarges the printed error estimates before reconstructing the margins.

The [accelerated log](results.txt) covers 112 orders, 52,658 spectral slices and 47,865,268,422 spatial evaluations. The least printed margins were $.0411312$ and $.1493604$ for charts L and S. The vertical frequency budget in Section 5 includes the factor $\beta$ in $V$. An earlier experimental grid omitted that contribution. I discarded that run and repeated the complete calculation with the larger grid. The review also clarified the range $1\le i<m$ used for $W_i^\flat$ in Lemma 5.

The [ordered scalar log](scalar.txt) covers the same 112 orders. Its printed summaries agree byte for byte with the accelerated log. The comparison covers the recorded extrema and bounds. We did not compare intermediate floating-point values. On the scalar log the two checkers passed, with conservative margins above $.0411310$ and $.1493603$. Thus the ordered run supplies the certificate without the matrix-library error assumption. Section 6 still applies to its scalar arithmetic.

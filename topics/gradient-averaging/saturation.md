# The sharp-crossing threshold for a nonprimitive prefix

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. ProgramComputer with OpenAI Codex. [Independent agent-assisted review](saturation-review.md). No Lean or Rocq verification or priority claim.

Take any positive prefix $h$ of $n$ steps, a distinguished step $a=1+b>1$, then any positive suffix of total length $T$. Write $D=1+\sum_{i<n}h_i$, $P=1+2T$. Either surrounding schedule may be empty. Use [the normalized unrestricted model](summary.md). Call the crossing **sharp** when the unrestricted endpoint worst gap equals the scalar crossing value $b^2/(2PD^2)$.

**General reduction.** A single closed interval of parameters depending only on the prefix, possibly empty, determines all its sharp crossings for every suffix. Section 1 gives a test for this interval. It needs no hypothesis about an obstruction to averaging.

**Application.** For the nonprimitive prefix $(3/2,7/4,3/4)$ the interval is $[0,q_{\star}]$, with $q_{\star}\approx0.89438$ specified exactly in Section 3. A crossing is sharp exactly when the suffix has endpoint worst gap $1/(2P)$ and $b\ge b_0$, where $b_0>0$ solves

$$
(1+q_{\star})b_0^2+q_{\star} P b_0=5P.
$$

Every such sharp crossing is strictly above the Huber benchmark. Even at $b=b_0$, some fixed convex average **strictly improves** the endpoint worst gap.

The [failure of the primitive test](finite-gap.md) prevents using the main sufficient condition in [the junction note](junction.md). Here a sharp bound on a larger class of data has equality cases with $y\ne0$, but all of them have a negative final lifted value. Such data cannot come from a smooth objective with a zero minimizer. This bypasses the refuted shortcut for this prefix. The averaging question for arbitrary prefixes and the case in which the optimum strictly exceeds all crossing witnesses remain open here.

## 1. A prefix interval that works for every suffix

At each prefix site $i$ use $g_i=\nabla f(x_i)$, $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert^2/2$ and the [ordered slacks](junction.md#a-suffix-bound-with-a-translated-reference-point) $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)$. Write $g=g_n$, $y=y_n$, $u=u_n$ and $v_i=g_i\cdot y_i-u_i$. In the relaxed prefix test keep the updates, the finite ordered inequalities $I_{ij}\ge0$ and $v_i\ge0$ but allow negative $u_i$. For $q\ge0$ put

$$
W(q)=\Vert x_0\Vert^2-q^2\Vert y\Vert^2-D^2\Vert g\Vert^2-2Du+2Dqv_n.
$$

Let $\mathcal Q(h)$ be the set of $q\ge0$ for which $W(q)\ge0$ on all these relaxed data, in every finite dimension. This is a closed interval, possibly empty, by continuity and concavity in $q$. Taking all gradients and values zero and a nonzero start shows $\mathcal Q(h)\subseteq[0,1]$.

**Proposition.** A crossing is sharp exactly when the suffix is Huber sharp and

$$
\mathcal Q(h)\cap\left[\max(0,\rho),D/b\right]\ne\varnothing,
\qquad
\rho=\frac{DP-b^2}{b(P+b)}.
$$

**Proof.** By [the sharp-crossing characterization](junction.md#converse-at-the-junction-and-a-test-for-every-sharp-crossing), in addition to the suffix condition we need a common $\alpha\in[0,1]$ such that (4) holds on every genuine prefix. Put $q=D(1-\alpha)/b$. Dividing the residual in (4) by $b^2/D^2$ gives the equivalent test

$$
W(q)+\frac{2D(P+b)}b(q-\rho)u\ge0,
\qquad 0\le q\le D/b. \tag{6}
$$

The interval condition implies (6) because $u\ge0$ on genuine prefixes. Conversely a scalar constant-gradient-one prefix started at $D+\varepsilon$, with $y_i=u_i$ and $\varepsilon>0$, has $u=y=\varepsilon$, $v_i=0$ and $W(q)=(1-q^2)\varepsilon^2$. These are genuine data by interpolation. Sending $\varepsilon$ to zero from above in (6) after division by $\varepsilon$ forces $q\ge\rho$.

It remains to test (6) on an arbitrary relaxed prefix, whose final lifted value $u$ can have either sign. The key is to add one scalar coordinate with **exactly the opposite lifted value at the last site**. For $M>0$ use the constant gradient $M$, start $DM-u/M$ and lifted data

$$
\widehat y_i=\left(\sum_{j=i}^{n-1}h_j\right)M-u/M,\qquad
\widehat u_i=M\widehat y_i.
$$

All its finite comparisons and all $\widehat v_i$ vanish. In the direct sum the final lifted value is zero, while all earlier lifted values become positive for large $M$ by strict positivity of the steps. Thus the combined data admit the zero minimizer and a smooth convex interpolant. It is immaterial that the scalar data alone need not do so. The universal estimate extends to arbitrary starts by dilation.

The scalar contribution to $W(q)$ is $(1-q^2)u^2/M^2$, by expansion. Applying (6) to the combined prefix therefore gives

$$
W(q)+(1-q^2)u^2/M^2\ge0.
$$

Letting $M\to\infty$ proves $q\in\mathcal Q(h)$. This repair uses unrestricted dimension and works without an extremizer.

Suppose $\mathcal Q(h)=[q_-,q_+]$ is nonempty. Since $D/b-\rho=(D+b)/(P+b)>0$, the intervals intersect exactly when $q_-\le D/b$ and $\rho\le q_+$. The latter condition is equivalent to $(1+q_+)b^2+q_+P b\ge DP$. Its left side increases strictly on the positive axis. Thus for a Huber-sharp suffix the range is

$$
b_{\min}\le b\le b_{\max},\qquad
(1+q_+)b_{\min}^2+q_+P b_{\min}=DP,\qquad
b_{\max}=D/q_-,
$$

where $D/0$ means no finite upper bound. At $b=b_{\min}$ we have $q_+=\rho<D/b$, so the range is nonempty even for a singleton prefix interval.

**Corollary.** With both surrounding schedules fixed, only the smallest sharp crossing can obstruct averaging above the benchmark. This consequence was identified in the [junction review](junction-audit.md#additional-deduction-for-review). Here is a direct argument from (6).

If $b>b_{\min}$ is sharp, then $\rho<q_+$ and $\rho<D/b$. Take $q=\min(q_+,D/b)$. It lies in the intersection and satisfies $q>\rho$. Thus (6) gives slack of at least $c u$ with $c=2D(P+b)(q-\rho)/b>0$. Undoing the division in (6) and applying (1) of [the junction proof](junction.md#a-suffix-bound-with-a-translated-reference-point) gives

$$
2P f_N+(b/D)^2 c f(y)\le(b/D)^2\Vert x_0\Vert^2,
$$

because $u\ge f(y)$ by smoothness. The average of $x_N$ and $y$ with weights proportional to $2P$ and $(b/D)^2 c$ has worst gap strictly below $b^2/(2PD^2)$ by convexity. It is admissible since $y=(1-1/a)x_n+x_{n+1}/a$.

**A necessary norm bound.** For any sharp crossing choose $q\in\mathcal Q(h)$. For arbitrary finite prefix data satisfying only the finite comparisons, translate all points by $-y$ and all values by $-u$, keeping the gradients fixed. The new $v_i$ equal $I_{ni}\ge0$. These are relaxed data with last lifted point and value zero. Applying $W(q)\ge0$ gives $\Vert x_0-y\Vert^2\ge D^2\Vert g\Vert^2$, the weak test of [the finite-pair note](finite-gap.md). That test does not imply the primitive inequality.

For the remainder take $h=(3/2,7/4,3/4)$, $D=5$. We show $[0,q_{\star}]\subseteq\mathcal Q(h)$ by a weighted identity. A matching relaxed planar history excludes every larger $q$.

## 2. An equality pattern that rules out positive $u$

The calculation uses $\delta_i=g_i-g$ and a positive linear combination of interpolation slacks. The purpose of the coefficients below is to force the following relations whenever $W(q_{\star})=0$.

1. All $v_i$ vanish, as do $I_{10}, I_{13}, I_{31}$.
2. For certain positive $r,e$ one has $\delta_2=0$ and $\delta_0+r\delta_1+e y=0$.

Indeed, $I_{10}=I_{13}=0$ and $v_i=0$ say that $g_0,g_1,g_3$ have equal inner product with $y_1$. Thus $\delta_0,\delta_1$ are orthogonal to $y_1$, which forces $y\cdot y_1=0$. Also $I_{31}=0$ implies $\delta_1\cdot y=0$. The recurrence gives

$$
y_1=y+\tfrac52g+\tfrac34\delta_1+\tfrac34\delta_2.
$$

Taking its inner product with $y$ proves the decisive identity

$$
u=g\cdot y=-\tfrac25\Vert y\Vert^2.
$$

A genuine history has $u\ge0$, proving the required exclusion.

## 3. Exact coefficients

Let $s$ be the root in $(3.998848,3.998849)$ of

$$
p(s)=61479s^3-167400s^2-1254400=0.
$$

The endpoint signs are negative and positive respectively, and $p'(s)=s(184437s-334800)>0$ throughout the interval. Set

$$
r=\frac{28}{9s},\quad e=\frac{11s}{10}-\frac89-\frac{784}{81s},
\qquad z=\frac43-\frac{23s}{80},\quad
m=\frac ze,\quad q_{\star}=\sqrt{1-ez}.
$$

The meaning of the parameter $s$ comes from the equality example below. It maximizes $ez$ locally along that family, since $(ez)'=-p(s)/(97200s^2)$. Numerically $q_{\star}$ is about $0.89438$. Only the isolating interval and polynomial are needed for the proof.

Compute eight weights and two quadratic coefficients in the following order. Read each row from left to right.

| First coefficient | Second coefficient |
| --- | --- |
| $A=9/2-2m$ | $B=(8mr+5A-21)/3$ |
| $C=(16A-10B-60)/3$ | $J=(9-3A+3B-C)/8$ |
| $D'=A-B+7/2-8rJ/3$ | $E=(8A+35)/5-B-D'$ |
| $F=10+10E/3-C$ | $G=2zr-A+B+E+D'-7/2$ |
| $H=2Je-E+C+F-3/2$ | $K=3E/4+C/4+F/4+9/16$ |

Use the following matrix $L$, indexed from zero.

| $i$ | $L_{i0}$ | $L_{i1}$ | $L_{i2}$ | $L_{i3}$ |
| --- | --- | --- | --- | --- |
| 0 | 0 | $A$ | 0 | 0 |
| 1 | $B$ | 0 | $E$ | $D'$ |
| 2 | $C$ | 0 | 0 | $F$ |
| 3 | 0 | $G$ | $H$ | 0 |

Set

$$
w_i=\tfrac12\sum_{j=0}^3(L_{ij}-L_{ji})\quad(i<3),\qquad
V=\delta_0+r\delta_1+e y.
$$

The nonzero entries of $L$, the $w_i$ for $i<3$, $5-\sum_{i<3}w_i$, $m$, $mK-J^2$, $e$, $z$, and $1-ez$ are all strictly positive. These signs follow by interval substitution on the isolating interval. The [checker](check_saturation.py) bounds the numerator and denominator of each rational function separately by summing termwise lower and upper bounds.

Collect the nonnegative weighted comparisons in

$$
S(q)=\sum_{i,j=0}^3 L_{ij}I_{ij}+2\sum_{i<3}w_i v_i
+2\left(5(1+q)-\sum_{i<3}w_i\right)v_3.
$$

For every $q\ge0$ the certificate identity is

$$
W(q)=S(q)+m\Vert V\Vert^2+2J V\cdot\delta_2+K\Vert\delta_2\Vert^2
+(q_{\star}^2-q^2)\Vert y\Vert^2.
$$

To verify the identity, the terms involving the $v_i$ cancel by the definition of $w_i$ and $I_{ij}=(g_i-g_j)\cdot y_i-v_i+v_j$. It suffices to expand the remaining terms in one scalar coordinate. For a matrix derivation write $\delta=(\delta_0,\delta_1,\delta_2)^{\mathsf T}$, $\tau=(4,5/2,3/4)^{\mathsf T}$, treat $h$ and $w$ as columns, and let $R$ have the following rows.

| $i$ | $R_{i0}$ | $R_{i1}$ | $R_{i2}$ |
| --- | --- | --- | --- |
| 0 | $1/2$ | $7/4$ | $3/4$ |
| 1 | 0 | $3/4$ | $3/4$ |
| 2 | 0 | 0 | $-1/4$ |

Then the first three $y_i$ form the column $y\mathbf 1+\tau g+R\delta$. Let $B_0$ be the leading three-by-three block of $\mathrm{diag}(L\mathbf1)-L$. Direct multiplication gives $B_0^{\mathsf T}\tau=10h$. This cancels the mixed terms in $g$ since $x_0=y+5g+h^{\mathsf T}\delta$. At $q=q_{\star}$ the remaining quadratic in $(\delta,y)$ is

$$
\delta^{\mathsf T}\left(hh^{\mathsf T}-(B_0^{\mathsf T}R+R^{\mathsf T}B_0)/2\right)\delta
+2 y(h-w)^{\mathsf T}\delta+ez y^2.
$$

On subtracting the quadratic in $V,\delta_2$, every entry vanishes as a rational function of $s$ except the $\delta_1$ diagonal and the two symmetric $\delta_0,y$ entries. With $\Delta=891s^2-720s-7840$ these residuals are $p(s)/(120s\Delta)$ and $p(s)/(240\Delta)$ respectively. Thus all entries vanish at the specified root.

The displayed identity proves $[0,q_{\star}]\subseteq\mathcal Q(h)$. In particular the quadratic in $V,\delta_2$ is positive definite. Equality gives exactly the constraints needed in Section 2. For smaller $q$ there is also a positive multiple of $\Vert y\Vert^2$.

## 4. Matching relaxed history

Take perpendicular vectors $y,\delta_1$ of squared lengths $1,se$ and set

$$
g=-\tfrac25 y-\tfrac3{10}\delta_1,\qquad
\delta_0=-r\delta_1-e y,\qquad \delta_2=0.
$$

Use $g_i=g+\delta_i$ for $i<3$, $g_3=g$, $x_3=g+y$, and reconstruct preceding iterates backwards from the steps. Set $u_i=g_i\cdot y_i$ so that all $v_i=0$. The only nonzero finite comparisons are

$$
I_{02}=I_{03}=e(99s-280)/180,\qquad I_{21}=9es/40,\qquad I_{30}=e.
$$

They are positive by the isolating interval. Their positions all have zero weight in $L$. The quadratic remainder vanishes except for $q_{\star}^2-q^2$. Thus $W(q)=q_{\star}^2-q^2$, excluding $q>q_{\star}$. This is a relaxed test only. In particular $u_3=-2/5$.

## 5. Strict improvement, including the smallest sharp crossing

By Section 1 the exact range for a Huber-sharp suffix is $b\ge b_0$. Since $q_{\star}<1$, this implies $2b^2+Pb>5P$, so the crossing strictly exceeds the benchmark. Choose $q=\max(0,\rho)$ and $\alpha=1-bq/5$. Then $0\le q\le q_{\star}$ and (6) is a sum of nonnegative terms for genuine data. Any maximizing trajectory must have equality in (6), because it saturates the bound obtained by combining (4) and the translated suffix estimate (1) of [the junction note](junction.md). In particular $W(q)=0$. Sections 2 and 3 then force $y=0$ on **every** maximizing trajectory.

Here $y=x_3-g_3=(1-1/a)x_3+x_4/a$ is a fixed convex combination. For a direct uniform argument, let $U=b^2/(50P)>0$ be the sharp endpoint gap. On the compact normalized Gram set of the full schedule the quantities $f_N$ and $\Vert y\Vert^2$ are continuous. Thus some $\eta>0$ ensures $\Vert y\Vert^2\le U$ whenever $f_N\ge U-\eta$. Otherwise a limit of near-maximizers would contradict the vanishing of $y$ above. Choose a positive finite $C$ bounding $\Vert y\Vert^2/2$ on the entire normalized feasible set.

Smoothness gives $f(y)\le\Vert y\Vert^2/2$. For $0<\theta<\min(1,\eta/(2C))$, convexity bounds the gap at $(1-\theta)x_N+\theta y$ by $U-\theta U/2$ on the near-maximizers and by $U-\eta/2$ elsewhere. This one fixed average strictly improves the endpoint. If $T=0$, combine the two contributions to $x_4=x_N$. No uniqueness of the optimal weights is asserted.

## Reproduction

Use Python 3.13 with SymPy 1.14.0 and assertions enabled. From this directory run `python3 -B check_saturation.py`. It should print `PASS. Positive flow, quadratic identity and matching relaxed equality.` The checker uses exact polynomial remainders and rational interval bounds. It verifies the certificate algebra and relaxed example. The prefix reduction and the averaging argument are on paper.

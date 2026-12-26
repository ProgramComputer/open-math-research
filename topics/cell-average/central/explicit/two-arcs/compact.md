# A compact sign test for the intervening even half-degrees

Proposed partial result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex, 26 December 2026. No Lean or Rocq verification.

**Theorem 1.** Under the arithmetic assumptions in Section 6, in the total-degree space of [Cui, Ding and Wu, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), a square attains the infimum at every weight $-1\le\theta\le1$ and both degrees $k=2n,2n+1$ when $n=2m$ and $128\le m\le4729$.

We use the [continuation](../../path.md) with the [modified auxiliary polynomial](../../bend/bend.md) of Lemma 2, [effective bend](../../effective-even/horizontal.md), both [horizontal](../../effective-even/finite.md) and [vertical](../../effective-even/vertical-finite.md) axis exclusions, and the [two-radius bound](../outer/outer.md). By these results it suffices to rule out $Q=G=W_e=0$ in the open positive quadrant, with both radii between 1 and 220, for every $0<t<1$. Here $t=(1-|\theta|)/(1+|\theta|)$ after ordering the axes. Continuation then produces the required positive rule up to $t<1$. Compactness gives a rule at $t=1$, the starting rule handles $t=0$, and reflection gives the extra odd degree. As in that argument the sharp boundary scale is $(1+|\theta|)z$. The infimum of the quotient in the question is therefore $1/((1+|\theta|)z)$.

The difficulty is to exclude all weights at once. The mixed terms in the projection can be negative. Taking absolute values even near equal weights would erase too much cancellation. We use the same principle as for the odd half-degrees. Monotone coefficients are averages of indicators of initial or final intervals. In one order of projection there is an extra change of column formula within each retained interval. We preserve its direction. A single traversal of the indices then controls all allowed cutoffs. Finally we interpolate the two angular variables separately. Only univariate arrays need the fine mesh.

## 1. The leading contribution

Use the [two orders of projection](../projection.md), with the larger radius in the row. Put $N=2m+1$, $M=C_m$, $C_i=(2i+1)(i+1)$, $z=M+\delta$, $d=z-tM$, $\rho=\delta(z-t)/(d(z-1))$ and $g_i=M-C_i$. As there, $s,r$ are the horizontal and vertical coordinates, $u=\sqrt{1-s^2}$, $v=\sqrt{1-r^2}$, $L^2=t^2r^2+d^2v^2/N^2$. The earlier projection paper states its estimates for $t\ge1/4$. Here we need only its identities. In their derivation the only weight restrictions are $t>0$ and positivity of the gaps. We use new estimates throughout the interval, including $t<1/4$. The following unit vector is always associated with the vertical axis.

$$
c=tr/L,\qquad \sigma=dv/(NL).
$$

Use $x=\cos(B/N)$ and $y=\cos(A/N)$ for column and row coordinates. Write $w=\sin(B/N)$, $S=Nw$, $R=N\sin(A/N)$. Thus $x=r,y=s$ in the first order and $x=s,y=r$ in the second. We have $1<B\le A<N\arcsin(220/N)$.

At a triple the projection gives $0=B_0+S_1+S_2$. We will prove positivity after multiplication by $xt/\delta$. This scaling keeps the terminal state of $tJ$ within the unit disk. The factor $x$ cancels a denominator at one end of the interpolation of the column. The scale also makes it possible to spend less of the leading term near $t=0$.

**Lemma 2.** On each rectangle used below, the leading term satisfies

$$
\frac{t B_0}{\delta} >
.3484+.6515(1-t)-3/N-\Lambda ,
\tag{1}
$$

where $\Lambda$ is the order-dependent cost given below.

**Proof.** The [proof of the exterior estimate](../outer/outer.md#1-keeping-the-scale-at-small-weights) gives $t(1+\rho)/\delta>(1-.6515t)/(1+2/N^2)$. Passing to $t(1+\rho Xtr^2/L^2)/\delta$ costs at most $3/N$, since $r>1/2$. Both estimates are independent of the lower bound on $R$ in that proof. We now need costs valid at small radii too.

Let $[B_-,B_+]\times[A_-,A_+]$ be the rectangle. Use

$$
\begin{aligned}
X_c&=\cos(B_+/N),& X_r&=\cos(A_+/N),\\
V&=\sin(B_+/N), & U&=\sin(A_+/N),\\
S_0&=\max(1,N\sin(B_-/N)), & R_0&=\max(1,N\sin(A_-/N)),\\
P&=.8/\sqrt{S_0}, & P_r&=.8/\sqrt{R_0}.
\end{aligned}
$$

The subscripts on $X_c,X_r$ distinguish these cosine bounds from the scalar $X$ in the projection. Put

$$
\begin{aligned}
D(T)&=\min(1,.8\sqrt{(2T+1)/(T(2T-1))}),\\
J_0(T)&=\min(1,1.83/\sqrt{T}),\\
Z(T,W)&=\min\left(\frac{1.254}{\sqrt N},
\frac{W^2(1.254+.8\log(2N/T))}{\sqrt{T}}\right).
\end{aligned}
$$

Here $T$ is a lower bound on the radius and $W$ an upper bound on the sine. At the vertical coordinate, $t|\beta|\le D(T)/r$ and $t|J(1)|\le J_0(T)$ by the same terminal bounds as in the exterior proof. At the horizontal coordinate $|u^2 Z_N(s)|\le Z(T,W)$ by [the leading estimates (4)](../sharpen/README.md#2-leading-terms-above-the-horizontal-band), since the shift in the real second solution is at most $\log(2/u)|P_N(s)|$. We have $|P_N(x)|\le P$ and $|P_N(y)|\le P_r$. Let $a_0=2/N^2$, $l_0=1+a_0$.

For the **first order**, use $d_0=D(S_0)/X_c$. Choose $(M_0,G_0)=(1,1)$ for $V\le1/2$ and $(2.32,1.39)$ otherwise. These bound $|M_f|/\delta$ and $|1-D-a-Au^2|$ respectively in equation (6) of the earlier leading estimates. Here $D,A$ in the absolute value are the scalars of that equation only. Set

$$
\begin{aligned}
\Gamma&=\big(V+1.254(2(NV)^{3/2}+\sqrt{NV})/N^2\big)/X_c,\\
F_1&=l_0 d_0 G_0+M_0 J_0(S_0),\\
F_2&=d_0(6V^2+6/N^2)+M_0\Gamma,\\
\Lambda_1&=.53/N+2V^2 l_0 d_0 Z(R_0,U)+P_r\min(F_1,F_2).
\end{aligned}
$$

Indeed (6) gives $F_1$ directly. For $F_2$ substitute $J(1)=r^2\beta-rv^2\gamma$ before bounding the coefficient of $sP_N(s)$. The coefficient comparison $6v^2+6/N^2$ there uses only $D\le2v^2$, $eh<.011$ and the displayed algebraic identities. It does not require $v<1/32$. The estimate $tv^2|\gamma|\le\Gamma$ uses the same derivative estimate with $t/L\le1/X_c$.

For the **second order** take

$$
\Lambda_2=.51/N+
\frac{l_0 D(R_0)}{\max(.5,X_r)}\left(Z(S_0,V)+P(a_0+1.51 V^2)\right)
+2.26 P V^2 J_0(R_0).
$$

This follows from projection Lemma 2 and the [leading identity (5)](../sharpen/README.md#2-leading-terms-above-the-horizontal-band). In the bracket multiplying $\rho d\beta$ the coefficient of $sP_N(s)u^2$ has magnitude at most $1.51$ since $|E_1|\le1$ and $e\zeta K/\delta\le1.501$. For the last term use $|1-hv^2|\le1.5$. This proves (1) with $\Lambda=\Lambda_1,\Lambda_2$ respectively. $\square$

## 2. Removing the weight from the interior of the sums

Use $i=1,\ldots,m-1$ for the row index and $j=m-i$ for its partner. For reference put

$$
K_i=\frac{(M+6)(4j+1)}{g_i g_{j-1}},\qquad
\lambda=\frac{z-t}{M+6}\in(0,1).
$$

On either axis use the [backward transfer](../transfer.md#1-propagation) applied to the two unit terminal states $(1,0)$ and $(0,1)$. Denote their entries at degree $k$ by $h_{k,l},q_{k,l}$ for $l=1,2$. In the row define

$$
H=h_{2i+1,1}(y),\qquad H'=h_{2i+1,2}(y),\qquad
D=P_{2i+1}'(y)/N^2 .
$$

Here the prime on $H'$ denotes the second state. In the column put $p=P_N(x)$, $f=wP_N'(x)/N$, and $V_x=Nw$. Use

$$
a_l=\frac N{2j}q_{2j,l}(x),\qquad
b_l=a_l+\frac{N}{w g_j}h_{2j+1,l}(x).
$$

These are the two limiting values of the normalized column operation. In fact the operation $(N/w)W_j^\flat(\alpha)$ on terminal vector $l$ equals

$$
a_l+\omega_j(b_l-a_l),\qquad
\omega_j=\frac{g_j}{z/\alpha-C_j}.
\tag{2}
$$

This follows directly from projection (3). The prime advantage of this normalization is that $b_2$ stays bounded at small $w$. Backward transfer gives $|h_{2j+1,2}|\le 2i w$.

### 2.1 First order

Here $x=r$. Define two sets of column entries as follows.

| Formula | $U$ | $V$ | $W$ |
|---|---|---|---|
| $K$ | $a_1$ | $a_2$ | $xa_2-h_{2j+1,1}(x)$ |
| $L$ | $b_1$ | $b_2$ | $xb_2$ |

For each formula define a quadratic in the nonnegative unit vector $(c,\sigma)$.

$$
F_i=K_i\left[
tH(cp-\sigma f)(cW-\sigma x a_1)
{}+D V_x x c(cU+\sigma V)
\right].
\tag{3}
$$

Use $F_i^K,F_i^L$ for the respective choices. The labels in the table are local to these two formulas.

**Lemma 3.** In the first order the normalized mixed sum $xt(S_1+S_2)/\delta$ is

$$
\lambda\sum_i \frac{g_i}{z-C_i}\frac{g_{j-1}}{z-t C_{j-1}}
\left[(1-\omega_j) F_i^K+\omega_j F_i^L\right],
\tag{4}
$$

where $\alpha=t$ in (2) and the $D$ term in each $F_i$ must be multiplied by $X$.

**Proof.** In the [projection table](../projection.md#3-transfer-of-the-mixed-terms), the states of $\mathcal B$ and $tJ$ are $(N/w)(cp-\sigma f)(-\sigma,c)$ and $c(c,\sigma)$ respectively, since $\beta L=cp-\sigma f$. The latter immediately gives the $D$ term of (3) with multiplier $X$. For the first state, $q=d/t$ satisfies $\sigma/c=qw/(Nx)$ and $\omega_j=g_j/(g_j+q)$. Hence

$$
x\sigma\omega_j\frac{N}{wg_j}h_{2j+1,1}(x)
=c(1-\omega_j)h_{2j+1,1}(x).
$$

This accounts for the subtraction in the $K$ column of the table. It removes the potentially large $1/w$ in $b_1$ from the first term before relaxing the direction. Substitute the first mixed coefficient of the projection to get (4). $\square$

### 2.2 Second order

Now $x=s$. Use the simpler quadratic

$$
G_i=K_i x\left[
p b_2 c(cH+\sigma H')+tD V_x b_1\right].
\tag{5}
$$

**Lemma 4.** In the second order the normalized mixed sum is

$$
\lambda\sum_i \frac{g_i}{z-tC_i}\frac{g_{j-1}}{z-C_{j-1}}G_i,
\tag{6}
$$

with the following substitutions. First replace each $b_l$ by $\widetilde b_l=a_l+\omega_j(b_l-a_l)$ with $\alpha=1$. In the first term replace $\widetilde b_2$ by $X\widetilde b_2-xwM_f\widetilde b_1/N$.

**Proof.** The row operation $tJ$ has state $c(c,\sigma)$. The first column has state $(N/w)p(-xwM_f/N,X)$, and the second column has state $(1,0)$. Apply (2) and the second mixed coefficient of the projection. $\square$

### 2.3 Averages of cutoffs

For the moment ignore the correction $X$ in (4), all substitutions in (6), the first fraction in (4) and the second fraction in (6). We will charge the errors in Section 4.

**Lemma 5.** Under these simplifications the first expression is a convex combination of zero and the sums

$$
\sum_{i\ge a} F_i^K+\sum_{i\ge b}(F_i^L-F_i^K),\qquad b\ge a .
\tag{7}
$$

The second is a convex combination of zero and the prefixes $\sum_{i\le b}G_i$.

**Proof.** For $\gamma\le1$ positive, $(M-C)/(z-\gamma C)$ is decreasing in $C$ since $z\ge M$. Thus the retained fraction in (4) is increasing in $i$. So is $\omega_j$ there. Take two independent uniform thresholds in $[0,1]$ and retain a term when its fraction exceeds the first threshold. Use formula $L$ when $\omega_j$ exceeds the second. The retained indices form a suffix of the row indices, with at most one change from $K$ to $L$. Taking the expectation gives (4) without $\lambda$. A third threshold retains the entire sum with probability $\lambda$. In (6) the retained fraction decreases in $i$, so the retained indices form a prefix. Empty ranges are allowed. $\square$

## 3. Computing sample bounds

At fixed angles every expression in (7) and every prefix in Lemma 5 is affine in $t$ for a fixed direction. The right side of (1) is also affine in $t$. Thus we need only their values at $t=0,1$. We allow **all** nonnegative unit vectors at each endpoint. We never infer the sign for an intermediate weight by interpolating the actual spectral root.

For a quadratic $a c^2+b\sigma^2+d c\sigma$ the minimum on that quarter circle is

$$
Q(a,b,d)=\frac{a+b-\sqrt{(a-b)^2+\min(0,d)^2}}2 .
$$

For $d\ge0$ take the smaller diagonal entry. For $d<0$ taking absolute values of the coordinates can only decrease the quadratic, so its full-circle minimum is attained in the quarter circle. At $t=0$ the first order has no $\sigma^2$ term. The cheaper lower bound $\min(0,a)+\min(0,d)/2$ suffices there.

In [states.hpp](states.hpp), each column formula in (3) is stored as five coefficients. They multiply $tHc^2,tH\sigma^2,tHc\sigma,Dc^2,Dc\sigma$ in that order. The first and fourth coefficients of the $L$ formula also give the two factors $K_i x p b_2$ and $K_i x V_x b_1$ in (5).

For (7), sum the coefficients of each formula backwards. At index $a$, keep the least quadratic lower bound seen for the **difference** suffixes including the empty one. Add it to the bound for the ordinary $K$ suffix starting at $a$. This allows separate directions in the two suffixes, a valid lower bound for their sum in a common direction. For (5) sum forwards and evaluate the quadratic lower bound at each prefix, adding the direction-independent part for $t=1$. In each order take the least lower bound including zero. The routine `sign` performs both traversals in a single loop.

## 4. Interpolation and the cost of the simplifications

Gridding all pairs of fine angles would be expensive. Instead use coarse grid points for (7) and refine **only the individual factors**. All bounds in this section refer to exact operations. Section 6 deals with rounding.

### 4.1 Interpolation of one factor

On a coarse interval with mesh spacing $h$, take fine spacing $h_0=h/4$. Extend the fine samples by ten steps at each end. Let $\Delta=(2I-S_+-S_-)/4$, for shifts by one fine step, and $\mathcal L$ the piecewise linear interpolant on the coarse mesh. For a trigonometric polynomial $P$ consider the following maxima.

* $M_0$ bounds $|P|$ on the coarse nodes.
* $M_1$ bounds $|P-\mathcal LP|$ on the fine nodes in the unextended interval.
* $M_2$ bounds $|\Delta P|$ on those same fine nodes.
* $M_4$ bounds $|\Delta^2 P|$ at fine nodes, including eight steps of extension at both ends.

**Lemma 6.** If all frequencies have magnitude at most $d$, then

$$
|P-\mathcal LP|\le M_1+.5M_2+2.21M_4+
(dh_0/2)^{22}\sup_{\mathbb R}|P|.
\tag{8}
$$

**Proof.** This is the local interpolation estimate used for the odd orders. We include the derivation from the [sine interpolation formula](../../odd-exchange/full-square/sign.md#31-a-one-dimensional-interpolation-lemma). Between adjacent fine nodes write the fractional position as $w_0$. Use the multipliers there at the two endpoints for $v=1-w_0,w_0$, truncated after the term of order ten in $\Delta$. The coefficients are

$$
v\prod_{r=1}^j\frac{r^2-v^2}{r(r+1/2)},\qquad 0\le j\le10 .
$$

At frequency $\omega$ the shift operator $\Delta$ has multiplier $\sin^2(\omega h_0/2)$. Thus the truncated combination agrees with evaluation of the exponential through order 21 at frequency zero. Differentiating shows that it reproduces all polynomials of degrees through 21. It uses exactly the available stencil from index $-10$ through $11$, so by uniqueness it is the 22-point Lagrange formula.

The zeroth terms give fine linear interpolation, which differs from $\mathcal LP$ by at most $M_1$. The two coefficients at order $j$ are nonnegative and sum to at most $\binom{2j}j/4^j$ by the cited formula. The bound at $j=1$ is $1/2$, and the sum from 2 through 10 is below $2.21$. Since the absolute coefficients of $\Delta$ sum to one, each order $2$ through $10$ uses at most $M_4$. For the Lagrange remainder, pair opposite nodes to bound

$$
\frac{\prod_{j=-10}^{11}|w_0-j|}{22!}
\le\frac{\prod_{j=0}^{10}(j+1/2)^2}{22!}
=\binom{22}{11}16^{-11}\le2^{-22}.
$$

Iterating Bernstein's inequality gives $\sup|P^{(22)}|\le d^{22}\sup|P|$. This proves (8). The same statement holds for finite vectors in any norm by applying the scalar estimate to unit dual functionals. $\square$

### 4.2 Pairing the factors

For a five-tuple $(a,b,d,e,f)$ of column coefficients as in Section 3, the two parts have norms $\max(|a|,|b|)+|d|/2$ and $|e|+|f|/2$. They bound evaluation on every nonnegative unit direction because $c^2+\sigma^2=1$ and $c\sigma\le1/2$. In the first two rows of the table take the larger of the two norms for formulas $K,L$ at each stencil operation. Absolute values in the last two rows act on the indicated $L$ coefficients.

| Part | Column norm | Row norm |
|---|---|---|
| 1 | First part | $\lvert H\rvert$ |
| 2 | Second part | $\lvert D\rvert$ |
| 3 | $\lvert K_i x p b_2\rvert$ | $\lvert H\rvert +\lvert H'\rvert /2$ |
| 4 | $\lvert K_i x V_x b_1\rvert$ | $\lvert D\rvert$ |

Let $v_{il},e_{il}$ be $M_0$ and $M_1+.5M_2+2.21M_4$ for column part $l$, and $v_{il}',e_{il}'$ the analogous row quantities. Write $b_{il}=v_{il}+e_{il}$ and $b_{il}'=v_{il}'+e_{il}'$. In this section the analytic tails in (8) are reserved for Section 6. Define

$$
P_{il}=b_{il} b_{il}',\quad
P_l=\sum_i P_{il},\qquad
E_l=\sum_i\left[e_{il}b_{il}'+v_{il}e_{il}'\right].
\tag{9}
$$

These $P_l$ are scalar bounds, unrelated to the Legendre polynomials. The interpolation loss for (7) is at most $E_1+E_2$. For (5) it is at most $E_3+E_4$. Indeed bilinear interpolation of a product is the product of the linear interpolants. Change the column first and then the row to obtain (9). A switched suffix uses only one formula at each retained index, even though we compute its lower bound by subtracting two suffixes. Apply this interpolation argument at **fixed cutoffs and direction**, before using the sample lower bounds. We never interpolate a minimum of quadratics.

### 4.3 Restoring the coefficients

Let

$$
J_F=\frac{5.74}N(.474 V^2+2.15U^2),\qquad
J_R=\frac{5.74}N(.474 U^2+2.15V^2).
$$

These bound $|X-1|$ in the respective orders. In fact the [projection formula](../phase/horizontal.md#1-scale-and-leading-terms) gives the cost $ehv^2\le.473\delta v^2/N$ and a coefficient of $u^2\delta/N$ of magnitude at most $1+1.501\cdot1.5\cdot.501$.

For the first order the following amount covers all the simplifications of (4) and the interpolation.

$$
L_F=J_F P_2+\sum_i\frac{5.74}{g_i}(P_{i1}+P_{i2})+E_1+E_2 .
$$

First remove the factor $X$ where it occurs, keeping all the fractions bounded by one. The omitted fraction then differs from one by $\delta/(g_i+\delta)$.

For the second order take

$$
\begin{aligned}
T&=\frac{19P}{N^2}\sum_i\max(b_{i2},b_{i4}) b_{i3}',\\
Z&=\sum_i \frac{5.74 K_i}{g_j}
\left(b_{i3}'P \frac{2iN}{g_j}+b_{i4}'\frac{N^2}{g_j}\right),\\
L_R&=J_R P_3+\sum_i \frac{5.74}{g_{j-1}}(P_{i3}+P_{i4})
+(1+J_R)Z+T+E_3+E_4 .
\end{aligned}
$$

Indeed $\widetilde b_1$ lies between $a_1$ and $b_1$. Thus $K_i x V_x|\widetilde b_1|$ is controlled by the maximum of the second and fourth column bounds. Since $|M_f|<19$, this proves the allowance $T$ for the term containing $M_f$ in Lemma 4. Then $1-\omega_j\le5.74/g_j$ and

$$
|a_2-b_2|\le 2iN/g_j,\qquad V_x|a_1-b_1|\le N^2/g_j
$$

give $Z$ for replacing $\widetilde b_l$ by $b_l$ before removing $X$. The remaining steps are the same as in the first order, using $g_{j-1}$ for the omitted fraction.

## 5. Finite sign test

For each $m$ the [checker](compact.cpp) covers $1\le B\le A$ up to the following bounds.

| Range of $m$ | Required upper angle | Maximum column step | Maximum row step |
|---|---|---|---|
| 128–255 | 265 | $.875$ | $1.25$ |
| 256–4729 | 228 | $1.125$ | $1.75$ |

The function $N\arcsin(220/N)$ decreases in $N$, so it suffices that $257\sin(265/257)>220$ and $513\sin(228/513)>220$. Both follow by truncating the sine series after the negative seventh-degree term. The lists `cols,rows,wideX,wideY` in `main` use triples of starting point, step and number of steps. Their exact dyadic endpoints cover the stated ranges without gaps. Rectangles with $B_-\ge A_+$ can be skipped by continuity from $B<A$. On all retained rectangles we have $X_c,X_r>.5$.

In a rectangle take the minimum sample scores of Section 3 over all coarse corners used by the triangle $B\le A$. In particular, writing $h_x,h_y$ for the coarse steps, a corner $(b,a)$ need only be tested for $b-h_x\le a+h_y$. A cell meeting the triangle satisfies this at all its corners. Write $F_1^\ast,F_0^\ast,G_1^\ast,G_0^\ast$ for the four minima in the respective orders and at the indicated weight endpoints.

**Lemma 7.** With an allowance for Section 6 the following lower bounds for $xt(B_0+S_1+S_2)/\delta$ suffice.

$$
\begin{aligned}
\mu_F&=X_c(.3484-3/N-\Lambda_1)+
\min(F_1^\ast,F_0^\ast+.6515X_c)-L_F,\\
\mu_R&=X_c(.3484-3/N-\Lambda_2)+
\min(G_1^\ast,G_0^\ast+.6515X_c)-L_R .
\end{aligned}
\tag{10}
$$

**Proof.** The checker tests $\Lambda_i<.31$, so the right side of (1) is positive. Thus we can replace $x$ by $X_c$ in its contribution. Apply Lemma 5 to the other part with all angular variables fixed. Each simplified expression with fixed cutoffs and direction obeys the interpolation bounds of Section 4.2 at both weight endpoints. Combine the two inequalities with coefficients $t$ and $1-t$ and then take the smaller endpoint bound. The costs in Section 4.3 hold for all choices including the true direction. This proves (10). $\square$

## 6. Arithmetic and tails

Assume Clang with binary64 round to nearest, correctly rounded basic operations and square root, gradual underflow, no reassociation or contraction, and the same arithmetic lane by lane for the vector operations. We allow absolute error $10^{-12}$ in the natural logarithm on the input interval $[2,19000]$. Keep assertions enabled. The estimates below bound the combined effect on (10) by $.002$. No accuracy assumption on a matrix library is needed.

### 6.1 State estimates

At real angles the Legendre state $(P_k,wP_k'/k)$ is obtained from $(P_{k-1},wP_{k-1}'/(k-1))$ by multiplying the second coordinate by $(k-1)/k$ and applying a rotation with cosine $x$ and sine $w$. Start with $(1,0)$ at degree zero. Each exact state has norm at most one, and so does each state of the backward transfer. In `Engine::axis` the stored row derivative is recovered as the second forward entry times $k/(N^2\sin(A/N))$. The two column $a_l$ are calculated by one backward rotation, before the diagonal scaling.

All extended angular samples are dyadic numbers between $.25$ and $273$, divided by $N$ for trigonometric evaluation. Thus the arguments have magnitude at most $1.063$, and $N$ times the sine exceeds $.249$. The Taylor polynomials `sins,coss` have omitted absolute terms below $10^{-29}$, with the sine remainder also below $10^{-29}$ times the input. Their relative errors including formation of the argument are below $4\cdot10^{-15}$. For example the Horner steps $1-\alpha u$ after computing the squared argument have $\alpha\le1.063^2/12$ except at the outer cosine step and $\alpha\le1.063^2/20$ except at the outer sine step. Nested exact values are between $1-\alpha$ and one. The rounded argument, squaring, multiplication and division cost less than $6\cdot10^{-16}$ relatively in each coefficient product before accounting for error in $u$. An inner step propagates relative error by at most $.106$ and adds less than $3\cdot10^{-16}$. At the outer step the multiplier is below $1.31$. The final sine multiplication also fits the stated bound.

A computed state of norm at most $1.01$ incurs less than $6\cdot10^{-15}$ error in norm from the two trigonometric errors per step. The arithmetic of the rotation and diagonal scaling costs less than $4\cdot10^{-15}$ per step by summing absolute operation errors. Exact steps have norm at most one. Induction through $N\le9459$ gives total state error below $\epsilon=10^{-10}$.

### 6.2 Bounds for the four parts

Use $A_j=N/(2j)$ and $T_j=N^2/g_j$ in this section only. We have

$$
\sum_i K_i<11,\qquad \sum_i K_i A_j<24,\qquad \sum_i K_i T_j<6000 .
\tag{11}
$$

Indeed $K_i\le1.26/(i+1)$ by $g_i=j(N+2i+2)$, $g_{j-1}=(i+1)(N+2j)$ and $(N+2i+2)(N+2j)\ge2N^2$. Use $\sum_{i=1}^{m-1}1/(i+1)\le\log m<8.47$, partial fractions in $1/(j(i+1))$ and $\sum_{j=1}^{m-1}1/j\le1+\log m$ for the first two estimates. For the third use $T_j\le N/(2i)+1$ and $\sum 1/(i(i+1))<1$.

The following table gives absolute bounds on sample norms and their numerical errors before interpolation. The column entries in both columns of the table have the common factor $K_i$ removed. The error estimates have an additional factor $\epsilon$ removed.

| Parts | Column bound | Column error | Row bound | Row error |
|---|---|---|---|---|
| 1, 3 | $2A_j+4$ | $7A_j+8T_j+8$ | $1.5$ | $1.5$ |
| 2, 4 | $410A_j+1.5T_j$ | $440A_j+1.6T_j$ | $.51$ | $4.2$ |

Here are details behind the bounds. Each $a_l$ has magnitude at most $A_j$, with error below $1.01 A_j\epsilon$ by the one-step rotation. The extra term of $b_2$ has magnitude at most $2iN/g_j\le2$ and error below $4.1 T_j\epsilon$, since $V_x>.249$. The subtraction in $W$ for formula $K$ has cost at most one and contributes at most $\epsilon$ of state error. For parts 1 and 3 each bound on the first three coefficients follows by the product estimate with $|p|,|f|\le1$ and errors below $\epsilon$. The column norm adds at most half the cross coefficient error, so the $T_j$ contribution is at most $1.5\cdot4.1T_j\epsilon$ before final rounding. For parts 2 and 4 use $V_x<273$ and $V_x(b_l-a_l)=T_j h_{2j+1,l}$. Each of the two coefficients therefore costs at most $273A_j+T_j$, with state error below $(276A_j+T_j)\epsilon$. Their norm uses weights $1,1/2$. Each remaining scalar product or division uses fewer than 40 operations in its dependency chain, including formation of $K_i$. The relative error in positive factors is below $10^{-13}$, with signed additions charged to the sum of the absolute terms. These extra errors fit the rounded-up table. For the row derivative use $|P_k'|\le k(k+1)/2$ and $k/(N^2\sin(A/N))\le1/.249$.

By (11), the column bounds sum to less than 93 and 18841 respectively. Column errors sum to less than $48257\epsilon$ and $20161\epsilon$. Thus the summed error in the products of any pair of parts used in one order is below

$$
\epsilon\left(1.5(48257+93)+.51\cdot20161+4.2\cdot18841+1\right)<.000017.
\tag{12}
$$

This covers the quadratic error in multiplying two perturbed factors.

### 6.3 Angular tails

The row factors are trigonometric polynomials of degree at most $N$ in $A/N$. In the column each transfer entry has degree at most $2i$ at degree $2j+1$. The second derivative-state entry $h_{2j+1,2}$ has a factor $w$ by the backward recurrence, with quotient of degree at most $2i-1$. Consequently $a_l,b_2$ and the shifted $W$ are polynomials of degree at most $2i+1$ in this trigonometric sense. The products $V_x b_l$ require no division. Parts 1 and 3 have frequency at most $2.02$ in $B$ and parts 2 and 4 at most $1.02$.

For all real angles the first column norm bound and both row bounds remain valid by contraction and the factor cancellation. The second column bound over the whole real line uses $1.5N$ in place of $410$, since $|V_x|\le N$. Its sum is below $351000$. The three tail factors in (8) satisfy

$$
(2.02\cdot1.125/8)^{22}<10^{-12},\quad
(1.02\cdot1.125/8)^{22}<3\cdot10^{-19},\quad
(1.75/8)^{22}<3.1\cdot10^{-15}.
$$

Thus the analytic tails add less than $10^{-7}$ to (9), even with six times the sample bounds for the opposite factor.

### 6.4 Total allowance

For the signed prefixes and suffixes the absolute sample bounds on the products sum to less than $10000$ per order. Each coefficient adds at most 4729 terms. The resulting rounding in each sum is below $10^{-8}$ by the usual product of at most 4735 factors $1\pm2^{-53}$ applied to the absolute terms. The map taking a quadratic to its minimum on the quarter circle is Lipschitz with constant one in the norm $\max(|a|,|b|)+|d|/2$. The cheaper bound at zero is also Lipschitz with constant one. In a switched sum at most three ordinary suffix errors enter, with an extra factor at most two if the two diagonal errors attain their bounds on different terms. Minimum operations over cutoffs and sample locations do not add errors. Evaluation of the explicit norm in $Q$ uses a sum of two squares, so rounding contributes below $10^{-8}$ on these scales. Possible underflow in a square contributes less than $10^{-150}$ after the square root. In all other calculations any underflow may be charged as an absolute error below $10^{-300}$ per operation before the subsequent scalings. No denominator depends on a small transfer entry. Together with (12) this gives an allowance $.00015$ for the sample bounds.

For (9) the stencil operator norms on the sample maxima are at most $1,2,1,1$ for $M_0,M_1,M_2,M_4$. Thus the error multiplier for $e_{il}$ is below $5$ and the one for $b_{il}$ below $6$, likewise for row terms. The same factors bound the magnitudes. The arithmetic in these short stencils contributes below $10^{-13}$ times the corresponding sample bounds. In particular the rule for $M_4$ uses coefficients $3/8,-1/4,1/16$ at distance $0,1,2$. Applying the product bound (12) with a factor at most $36$ gives $.000612$. Allow $.00065$ for either the size sums or the two interpolation costs together in one order. This includes analytic tails and numerical summation, since the positive majorants use fewer than 5000 additions and total less than $36\cdot10000$.

The coefficient losses multiplying the size estimates in Section 4.3 are below $.06$ for $J_F,J_R$ and below $.012$ for either omitted fraction loss. For $T$ one may use the sum of the envelopes of the second and fourth columns and the third row. This time the error before the factor $19P/N^2$ is at most $36\cdot2\cdot1.5(18841+20161)\epsilon$ plus $.00001$. The factor is below $.0003$. In $Z$ the row factors only are numerical transfers. Since $g_j\ge2N-1$, $2iN/g_j\le2$ and $N^2/g_j\le N$, (11) gives a total transfer error below $10^{-6}$ there. For example one can use

$$
6\epsilon\cdot11\cdot\frac{5.74}{2N-1}(3+4.2N)<10^{-6}.
$$

The extra cost from the simplifications is therefore below $.0001$ for numerical errors.

The remaining scalar estimates in `leading` use positive terms. For an input sine within relative error $4\cdot10^{-15}$ all radii are accurate to within $10^{-11}$ absolutely. The quantities $2T-1$ and the cosines in denominators are at least one and $.5$, respectively. For a direct relative estimate, the radius lower bounds have relative errors below $10^{-14}$. Each logarithm on the actual range $[2,19000]$ is larger than $.69$, with absolute error below $2\cdot10^{-12}$ including perturbation of its argument. Thus the individual positive factors, sums and products in $\Lambda_1,\Lambda_2$ have relative errors below $10^{-9}$ by the displayed formulas. The branch $V\le.5$ is unambiguous. All endpoint angles before division by $N$ are multiples of $1/8$, and $V=1/2$ would require $8B_+=4N\pi/3$. The finite comparison below separates them. Minima of positive quantities preserve a common relative error bound. The same estimates apply to $J_F,J_R$ and the coefficients of the other nonnegative costs. Including the sign tests, with all size sums checked below 10, an allowance $.00001$ for these scalar operations suffices.

The combined allowance is below $.002$. In particular the abort level $.002$ in the checker suffices for strict positivity.

## 7. Reproduction

Use Clang with C++20 support, two-lane vector extensions and the arithmetic assumptions in Section 6. Run the scalar checks first. Keep [states.hpp](states.hpp) alongside [compact.cpp](compact.cpp).

```sh
python3 -B constants.py
clang++ -std=c++20 -O3 -ffp-contract=off compact.cpp -o compact
./compact 128 4729 1 > full.log
```

The three arguments are the first and last values of $m$ and the stride. Use stride one for the complete check. Progress lines count processed rectangles, inner terms including padding, and the smallest computed margin so far.

## 8. Completion of the test

I ran the check with Apple Clang 21.0.0 on arm64 and Python 3.13.5, using the compilation flags of Section 7. The [stride-one log](full.log) covers 4,602 orders. In the first 128 orders there were 72 rectangles per order. In the remaining 4,474 orders there were 62 per order. This gives 286,604 rectangles in total, with 272,554,948,356 inner terms including padding. The smallest computed margin was $.0098048214$ at $m=256$ on the rectangle starting at $A=B=16$.

**Proof of Theorem 1.** Section 5 covers every possible pair of angles after the radius exclusions. At a putative simultaneous zero the scaled sum of Lemma 7 would vanish. On each rectangle its lower bound, for either order and every $0<t<1$, is at least the recorded minimum less the allowance of Section 6 and the last-place rounding of the printed minimum. This is greater than $.0078$. The contradiction excludes the remaining interior obstruction. The continuation with the modified auxiliary polynomial, the axis arguments and the endpoint limits described before Section 1 therefore give a nonnegative residual rule through degree $2n$. Averaging over the two coordinate reflections preserves the residual on every monomial of even degree in each coordinate and kills all others. This yields the inequality through degree $2n+1$. Since the maximizing square realizes equality, both infima are attained at that square. $\square$

The [independent agent-assisted review](review/review.md) preceded completion of the full run. After completion I reran the following checks here with assertions enabled.

```sh
python3 -B review/factors.py
python3 -B review/audit.py full.log
python3 -B review/log_check.py .
```

The first checks 192 mixed terms. The second checks the counts on all 143 progress lines, the final stride, total and threshold. Its independent 35-digit calculations on three rectangles agreed with the checker to within $1.58\cdot10^{-12}$.

The [logarithm check](review/log_check.py) repeats the leading-term computation with the same compiler and math library, including extra rectangles on the other side of the diagonal. For each distinct binary64 argument, remove a power of two to put the significand $y$ in $[1,2]$. Enclose $\log y$ and $\log 2$ using the first 20 terms of

$$
2\sum_{j\ge0}\frac{z^{2j+1}}{2j+1},
\qquad z=\frac{y-1}{y+1}.
$$

Since $0\le z\le1/3$, the tail is at most $18/(41\cdot8\cdot3^{41})$. Outward integer rounding in units of $2^{-90}$ gives an absolute error below $9\cdot10^{-16}$ on the 59,620 inputs checked. This supports the logarithm assumption on this system. The remaining arithmetic conditions of Section 6 still apply.

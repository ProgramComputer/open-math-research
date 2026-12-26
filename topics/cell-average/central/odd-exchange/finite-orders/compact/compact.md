# A finite sign test on the compact angle triangle

Argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex, 26 December 2026. [Independent agent-assisted review](../review/README.md) passed under the stated assumptions. No Lean or Rocq verification.

**Theorem.** At every odd half degree $257\le n\le8189$, both total degrees $k=2n,2n+1$ and every directional weight $-1\le\theta\le1$, a square attains the optimum of [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) for the ordinary total-degree space. The argument uses finite computations with the stated arithmetic assumptions.

This note completes the argument for these orders after the [quarter-square estimate](../outer/quarter.md) and [exterior estimate](../outer/far.md). Those estimates bound the magnitude of the mixed determinant contributions. Near the corner where both coordinates approach one, the two leading contributions can be large and positive. An absolute bound there would spend more than the entire available margin. We keep their signs.

There are two related obstacles. The coefficients depend on a continuous weight, and a spectral gap can be small near unit weight. An exhaustive angular test at fine resolution would also cost too much over thousands of orders. We remove the weight dimension by showing that its effect on the leading sums comes from monotone sequences and a common direction in a two-dimensional plane. A single traversal of the degree indices bounds all the needed weighted sums. To cover the continuous angles, we use a finer grid for the one-dimensional factors than for their products. The errors of the coarser product interpolation can then be estimated by just one additional sum on each rectangle.

## 1. Domain, coefficients and remainder

Use the [exchange proof](../../exchange.md), [tilted projection](../../oddshift/projection.md) and [exterior notation](../outer/far.md). Thus $n=2m-1$, $129\le m\le4095$, $N=2m$, $M=m(2m+1)$, $t=(1-|\theta|)/(1+|\theta|)$ and $z=M+t\sigma$. It suffices by [continuation](../../../path.md#4-continuation-of-the-nodes-and-weights) to exclude triples for every $0<t<1$. The coordinates after sorting satisfy

$$
x=\cos(b/N)\ge y=\cos(a/N),\qquad
u=\sin(b/N),\quad v=\sin(a/N),\quad S=Nu,\quad R=Nv.
$$

By the exterior estimate $0<b\le a<173$. All angles below are scaled unless otherwise stated. Index pairs have $j=m-i$, $h=j/m$, $l=i/m$, with $1\le i,j<m$. Use $G_i=M-B_{i-1}$ and write $V_j^+$ for the coefficient upper bound in (1) there.

### 1.1 Two lower bounds

**Lemma 1.** At a triple we have $a>3.2$ and $b>1.25$.

**Proof.** First suppose $a\le3.2$. We check positivity of the original plain row $P$, so temporarily use the original order of variables, even if $x<y$. Let $p=P_k$ be an ordinary Legendre polynomial and $C=k(k+1)/2$. For $1\le k\le N$ and $\cos(3.2/N)\le X\le1$ put $\lambda=C(1-X)$. We have $0\le\lambda\le C(3.2/N)^2/2\le2.57$. The Legendre expansion at one has terms

$$
\frac{(-\lambda)^s}{(s!)^2}\prod_{r=0}^{s-1}\left(1-\frac{r(r+1)}{2C}\right),\qquad 0\le s\le k .
$$

This follows by substitution into the differential equation. Differentiating gives $p'(X)/C$ with coefficients $(-\lambda)^s/(s!(s+1)!)$ times the product over $1\le r\le s$. For each series the alternating tail beyond the cubic starts with a nonnegative term and decreases in magnitude, by the ratio of the factorials. Hence

$$
\frac{p'(X)}{C}\ge1-\lambda/2+\lambda^2/12-\lambda^3/144-\lambda^2/(3C)>.14 .
$$

The cubic here decreases through $2.57$ and $\lambda^2/C\le(2.57)^2/M$. For values at degrees $0\le k\le2j$ we have

$$
P_k(X)\ge p_j^-:=1-t_j+(1-1/C_j)t_j^2/4-t_j^3/36,
\qquad t_j=C_j(3.2/N)^2/2 .
$$

Indeed $1-\lambda+\lambda^2/4-\lambda^3/36$ decreases and $\lambda^2/C\le t_j^2/C_j$. The constant polynomial satisfies the bound separately. Since $U_j$ has nonnegative Legendre coefficients and $U_j(1)\le M/G_j$, this bounds its negative part. In [remainder.hpp](remainder.hpp) the constructor of `Rest` checks

$$
\sum_{i=1}^{m-1}
\frac{2.905 M(4j+1)}{(M-C_i)(M-B_j)}
\frac{C_i\max(0,-p_j^-)}{G_j}<.087 .
\tag{1}
$$

The first coefficient bounds $A_i$ by the quarter-square calculation. Now $P/M\ge .14x-.087>0$ by the top term and $|P_{2i}'|\le C_i$. This is impossible at a triple.

For $b\le1.25$ use the sorted order again. At a joint zero the [exchange identity](../../exchange.md#2-exchange-and-the-squared-determinant) says the two terminal quantities

$$
r_Z\left(w_Z S_m/M+(1-w_Z+(z-M)/M)p_m\right),\qquad Z=X,Y ,
$$

differ by at most the normalized sum of the inner terms. Here $w_X,w_Y$ are the two weights $1,t$ in sorted order, and $r_Z$ is the normalized terminal coefficient of the exterior proof. This expression follows from $W_m=(S_m+D_X p_m)/(N+D_X)$ and its row counterpart. The bound on the difference is at most

$$
\sum_{i=1}^{m-1}\frac{2.907 M r_i^+}{G_iG_j}<.017
\tag{2}
$$

using the $R_i$ estimate in [Section 4 there](../outer/far.md#4-the-remainder) and the same endpoint bounds. The constructor checks this as `row`. At $b\le1.25$ all the Legendre polynomials through degree $N$ exceed $.60$ by $1-M(1-x)$. Thus both $S_m(x)/M$ and $p_m(x)$ exceed $.60$, the former by its nonnegative Legendre expansion. At $a>3.2$ we have $R>3.19$, so $|p_m(y)|\le.8/\sqrt R<.449$ and $|S_m(y)|/M\le2\nu(R)/R<.34$ by the energy and regular vector estimates in the exterior argument. Since $.96<r_X,r_Y<1.026$ and $(z-M)/M<.0001$, this contradicts (2). $\square$

### 1.2 Normalization

In [Section 1 of the exterior proof](../outer/far.md#1-scalar-constants) the finite difference estimate `sd` is also checked to be below $1.1/m=2.2/N$. Thus in the original order

$$
|V_m/t-1|\le 2.905(2.2/N+3/M+1/(M-1))<6.5/N .
$$

The corresponding estimates of $\xi_Z$ give $0\le\xi_Z\le3/N$ and therefore

$$
|\beta-1|\le (1-6.5/N)^{-1}(1-3/N)^{-1}-1<10/N,
\qquad \beta=r_Y/r_X .
$$

The lower bound on the leading constant in that proof improves to $1-.6557t$. Indeed the upper bounds on $\Sigma_1,\Sigma_2$ carry an extra factor $t$ if the denominators are taken at unit weight. This applies in either order since the leading constant is $1/\sigma$ or the original $V_m/(t\sigma)$.

Multiply the exterior equation by $xM/(z-t)$. This removes a denominator $x$ in the angular calculation. The new constant is at least

$$
x(1-.6557t)-.0001
$$

because $1\le(z-t)/M\le1+2/M$. The normalized remainder is no larger in absolute value than [bound (4) there](../outer/far.md#4-the-remainder). Section 4 below describes the computation of this bound on small angular rectangles.

## 2. The weight as a switch of two summands

Let $D_X=z/w_X-M$, $d=u/(Nx)$, $k=D_X d$, $c=1/\sqrt{1+k^2}$, $s=kc$. Every direction used below is a pair $c,s\ge0$ with $c^2+s^2=1$. For the column transfer from $N$ to $2i$ write $(H_1,H_2)$ and $(Q_1,Q_2)$ for its two rows, suppressing $i$. The convention is the state $(\Theta,-xJ/u)$ in the exterior proof. Let $p=P_N(x)$, $q=uP_N'(x)/N$, $\eta_i=1-2i/G_i$ and define two possible pairs of entries

$$
X_r^0=\frac{H_r}{d G_i}+\eta_i\frac{Q_r}{l},\qquad X_r^\infty=\frac{Q_r}{l},\qquad r=1,2.
$$

These are the limits of the column vector $Z_i$ of the exterior proof at $D_X=0$ and $D_X\to\infty$. In fact $Z_i$ is the convex combination of the two with weight $\omega_i=G_i/(D_X+G_i)$ on the first. We need the following modified entries for its perpendicular projection.

$$
Y_1^0=\eta_i Q_1/l,\qquad Y_2^0=X_2^0,\qquad
Y_1^\infty=Q_1/l,\qquad Y_2^\infty=Q_2/l-H_1 .
$$

**Lemma 2.** Define channels for $e\in\lbrace 0,\infty\rbrace$ by

$$
\begin{aligned}
F_{1j}^e(b)&=V_j^+ x(cp-sq)(cY_2^e-sY_1^e),&
G_{1j}(a)&=\Theta_j^y,\\
F_{2j}^e(b)&=V_j^+ xN^2 d c(c X_1^e+s X_2^e),&
G_{2j}(a)&=S_j(y)/N^2 .
\end{aligned}
$$

Write $U_j^e=\alpha F_{1j}^e G_{1j}+\lambda F_{2j}^e G_{2j}$ and put

$$
a_j=\frac{M-B_i}{z-w_X B_i},\qquad b_j=\frac{M-C_j}{z-w_Y C_j}.
$$

Then the exact normalized mixed sum is

$$
\sum_{j=1}^{m-1} a_j b_j\left[\omega_i U_j^0+(1-\omega_i) U_j^\infty\right],
\qquad \alpha=w_X,\quad \lambda=w_Y\beta .
\tag{3}
$$

**Proof.** In the perpendicular projection the term $-s\omega_i H_1/(dG_i)$ equals $-c(1-\omega_i)H_1$. This is the correction in $Y_2^\infty$. Hence $c(Z_i)_2-s(Z_i)_1$ uses exactly the indicated convex combination of $cY_2^e-sY_1^e$. The parallel projection uses the unchanged $X^e$. Substitution in [exterior (1)](../outer/far.md#2-a-perpendicular-pair-on-the-column) proves (3). $\square$

The transfer pair and the regular solution in these channels depend only on the angle and degree. The common direction $(c,s)$ will be treated as an additional free variable, subject in a few cases to one upper bound on $s/c$. The formula would be a poor relaxation without moving the $H_1$ term. In particular $H_1/(dG_i)$ can be large when $j$ is small.

### 2.1 Reduction to prefixes and switched suffixes

Let $A_{dj}$ bound $|F_{dj}^e G_{dj}|$ uniformly on a fixed angle rectangle for all directions and both entries. Write $A_d=\sum_j A_{dj}$ and $A_j^\ast=A_{1j}+A_{2j}$. In both orders, replace $\lambda$ by $w_Y$ at cost at most $10 A_2/N$. In increasing order of $j$, $a_j$ and $\omega_i$ are nondecreasing, while $b_j$ is nonincreasing. All three belong to $[0,1]$. This follows from the gap formulas and the nonpositive derivative of $(M-B)/(z-wB)$ in $B$.

In the original order $w_X=1$. Replace $a_j,\omega_i$ by one at cost at most

$$
E_P=\sum_j A_j^\ast\left(\frac3{M-B_i}+\frac6{G_i}\right)
$$

since $z-M<3$ and $|U_j^0-U_j^\infty|\le2 A_j^\ast$. Also replace $c,s$ by $1,0$. The quadratic form for either channel can be bounded by the norm of its real symmetric matrix. We use bounds $A_{dj}$ valid for this norm also, as specified in Section 3. For a symmetric matrix of norm at most $A$, changing direction from $(c,s)$ to $(1,0)$ costs at most $2s A$. To see this, take the scalar product of the sum and difference of the two unit vectors with the matrix between them. The product of their lengths is $2s$. Here $s\le 3\tan(b/N)/N$. If $b_1$ is the rectangle's upper column angle, the total cost is bounded by

$$
E_T=\frac{6\tan(b_1/N)}N (A_1+A_2) .
$$

The remaining nonincreasing factors $b_j$ make the sum a convex combination of prefixes of $U_j^0$, including the empty prefix. For example, retain an index if an auxiliary uniform variable on $[0,1]$ is below $b_j$. Taking expectations gives the sum.

In the reversed order $w_Y=1$. Replace $b_j$ by one at cost at most

$$
E_R=\sum_j A_j^\ast\frac3{M-C_j}.
$$

Retain each index if the same uniform variable is below $a_j$. Independently choose entry zero when a second uniform variable is below $\omega_i$. The selected indices form a suffix, possibly empty. On it, entries are first $\infty$, then zero. The sum is thus a convex combination of the sums

$$
\sum_{j\ge p_0} U_j^\infty+\sum_{j\ge p_1}(U_j^0-U_j^\infty),
\qquad 1\le p_0\le p_1\le m .
\tag{4}
$$

For example, with four indices, suppose the retention test first succeeds at $j=2$ and the choice of the zero entry first succeeds at $j=3$. Then $p_0=2$ and $p_1=3$. Expanding (4) gives $U_2^\infty+U_3^0+U_4^0$. If the zero entry is selected before the retained suffix starts, use $p_1=p_0$. Independence of the two tests ensures that the probability of retaining the zero entry at each index is exactly $a_j\omega_i$.

Throughout this relaxation all occurrences of $c,s$ in (4) refer to one common direction. We may lower-bound the two sums independently in that direction.

### 2.2 Sample scores

Each $U_j^e$ is a quadratic form in $(c,s)$. The column routine in [state.hpp](state.hpp) stores the three coefficients $A,B,C$ of $Ac^2+Bs^2+Ccs$ in $F_{1j}^e$, followed by the two coefficients $D,E$ of $Dc^2+Ecs$ in $F_{2j}^e$. The row routine stores the two corresponding $G$ factors.

For a triple of real coefficients $A,B,C$, the minimum on the unit quadrant is

$$
\frac12\left[A+B-\sqrt{(A-B)^2+\min(0,C)^2}\right].
$$

For $C\ge0$ take an endpoint. Otherwise the smaller eigenvalue has a unit eigenvector in the quadrant, as seen by replacing the vector's coordinates by their absolute values. For faster scoring when the rectangle starts at $b\ge8$ we replace the square root by $p+.414214 q$, with $p\ge q$ the two magnitudes under the root, using convexity of $\sqrt{1+x^2}$ on $[0,1]$. We also use the simpler lower bound $\min(0,D)+\min(0,E)/2$ on the second channel alone.

The routine `scoreAngles` traverses $j=m-1,\ldots,1$, keeping both sets of five suffix coefficients. It computes the following four lower bounds at a grid point.

- In the original order take $c=1,s=0$ and $\alpha=1$. For $\lambda=1,0$ subtract the maximum suffix value of entry zero from its total sum. This gives the minimum prefixes, called `orig` and `orig0`.
- In the reversed order take $\lambda=1$. For $\alpha=1,0$ keep the running minimum for the second sum of (4), including the empty sum. At $p_0$ this is over all $p_1\ge p_0$. Add the lower score for the first sum and minimize over $p_0$. These are `rev` and `rev0`. At $\alpha=0$ both scores use the simpler lower bound just given.

On some small rectangles with $m<320$, $b_1\le6$ and row starting below 12, we also use a bound `small` on the reversed order for $\alpha=1$ restricted to $s/c\le k_0=.127 b_1+.001$. Indeed when $t\ge.8$,

$$
\frac{s}c=\frac{(1-t)M+(z-M)}{t}\frac{\tan(b/N)}N\le k_0<1
$$

by $N\ge258$ and $\tan(b/N)\le1.001 b/N$. On this restricted quadrant either sum in (4) is bounded below by

$$
A+\frac{k_0^2\min(0,B-A)+k_0\min(0,C)}{1+k_0^2}.
$$

This follows by bounding $s^2$ and $cs$ separately.

## 3. Interpolating the separated channels

We give the interpolation argument before combining the scores into a single inequality. Keeping the direction fixed while interpolating is essential. We bound an arbitrary fixed prefix or switched suffix on a whole cell. Its lower scores at the four vertices may use different minimizers.

### 3.1 A local one-dimensional estimate

For a trigonometric polynomial $P$ of frequencies $k/N$ with $|k|/N\le d$, sample a coarse interval at spacing $H$ and its refinement at $h_0=H/4$. Use ten extra fine points at both ends. Put $D=(2I-S_+-S_-)/4$, with $S_\pm$ a shift by one fine step. Let $M_0$ be the maximum absolute value at coarse nodes, $M_1$ the maximum absolute deviation at fine nodes from the coarse linear interpolant, and $M_2$ the maximum of $|DP|$ at fine nodes. These three maxima use only the interval. For $M_4$ take the maximum of $|D^2P|$ over the interval extended by eight fine steps at both ends.

**Lemma 3.** If $L$ is coarse piecewise linear interpolation, then

$$
|P-LP|\le M_1+.5M_2+2.21M_4+(d h_0/2)^{22}\Vert P\Vert _{\infty} .
\tag{5}
$$

Here the last norm is over the entire real line. The first three terms are the computed interpolation error. The final term is an analytic tail.

**Proof.** Between two fine nodes use the [sine interpolation series](../../full-square/sign.md#31-a-one-dimensional-interpolation-lemma) on these two endpoints, truncated after $D^{10}$. With $w\in[0,1]$ the fractional position between nodes, the endpoint multipliers for a single frequency are obtained from

$$
A_v(z)=v\sum_{j\ge0} z^j\prod_{r=1}^j\frac{r^2-v^2}{r(r+1/2)},
\qquad v=1-w,w ,
$$

where $z=\sin^2(\xi/2)$ and $\xi$ is frequency times $h_0$. The full two-endpoint formula is exact near zero frequency and $D$ has multiplier $z$. Thus the truncated stencil reproduces exponentials to order 21 in frequency at zero. Differentiating 0 through 21 times at zero proves that it reproduces ordinary polynomials through degree 21. Its nodes range from $-10$ to $11$ relative to the first endpoint. By uniqueness it is ordinary Lagrange interpolation at those 22 nodes.

The terms of order zero give fine linear interpolation. By the same sine series proof the summed endpoint coefficients at each order $j$ are nonnegative and bounded by $\binom{2j}{j}/4^j$. The coefficient at order 1 is thus at most $1/2$, and the sum of the bounds from orders 2 through 10 is below $2.21$. On that stencil the powers $D^j$ for $2\le j\le10$ cost at most $M_4$ by the unit norm of $D$ and the eight-step extension. This proves the first three terms of (5).

For the Lagrange remainder use $\Vert P^{(22)}\Vert _\infty\le d^{22}\Vert P\Vert _\infty$ by iterating Bernstein's inequality with the rescaled period. Pairing the factors at symmetric nodes gives

$$
\frac{1}{22!}\prod_{r=-10}^{11}|w-r|
\le \frac1{22!}\prod_{r=0}^{10}(r+1/2)^2
=\binom{22}{11}16^{-11}\le2^{-22} .
$$

This proves (5). $\square$

### 3.2 Component envelopes and the two-dimensional error

The routines [in compact.cpp](compact.cpp) take the maxima in (5) componentwise, allowing both $e=0,\infty$. For a column triple use the bound

$$
\Vert (A,B,C)\Vert _{\triangle}=\max(|A|,|B|)+|C|/2 .
$$

It bounds the matrix norm by splitting the diagonal and off-diagonal parts. Use the same expression with $(D,0,E)$ for the second channel. At every fine point first take the indicated differences of the coefficients, then apply the norm. Thus the same estimate holds for any fixed direction, including directions chosen at a particular point of the angle rectangle and kept unchanged during interpolation. The row uses ordinary absolute values.

These are trigonometric polynomials. The entries of the column transfer have degree at most $N-2i$ in $b/N$ by the recurrence. The off-diagonal entry $H_2$ is divisible by $\sin(b/N)$ with quotient a polynomial in $x$ of degree at most $N-2i-1$. This follows by grouping terms by their odd number of sine factors. The factor $x$ included in both channels cancels the other possible denominator. The regular entries $p,q$ have degree at most $N$ in this angle. The resulting scaled frequency bounds are $d=2$ on the column and $d=1$ on the row. The functions at removable singularities here are defined by their polynomial extensions. All sampled sine and cosine values are positive.

Let $L_i=1/l$, $T_i=N^2/G_i$. In the next bounds only, $T_i$ is this coefficient, with no transfer norm intended. The contraction of the rotations and diagonal factors gives

$$
|H_2|\le(N-2i)|\sin(b/N)| .
$$

Indeed the first component starts at zero for the unit second vector and gains at most the sine magnitude each step. Since $G_i=(2j+1)(m+i)$, $N(N-2i)/G_i\le2$. In the first channel $|Y_1^e|\le L_i$, $|Y_2^e|\le L_i+2$. The global bounds in the triple norm for the two column channels are therefore

$$
V_j^+(2L_i+4),\qquad 1.5V_j^+(T_i+NL_i).
$$

The second follows by distributing $xN^2d$ before estimating the entries. For the row the bounds are $1,.51$ by contraction and the derivative expansion. The constructor `Engine` checks $\sum V_j^+ L_i<20.01$, $\sum V_j^+ T_i<8201$. The maximum fine spacing is $1.125/4$ on the column and $2/4$ on the row. Thus the sum of the analytic tails in (5) on the column is below $2.1\cdot10^{-7}$. On the row each tail is below $6\cdot10^{-14}$.

Write $P,Q$ for the coarse maxima of a column and row pair, and $E,F$ for their computed errors, the first three terms on the right of (5). For this pair the absolute bound on the product and the error of bilinear interpolation are respectively

$$
(P+E)(Q+F),\qquad E(Q+F)+PF ,
\tag{6}
$$

apart from the analytic tails and rounding addressed in Section 5. Indeed add and subtract the product of the column interpolant and the row function. Products of the two interpolants are exactly the corner interpolants on each grid cell. We use (6) for each channel and $j$. Its two expressions supply $A_{dj}$ and the contribution to the total interpolation loss $E_I$.

For a fixed prefix or a suffix with a fixed switch in (4), each $j$ occurs at most once, since indices after the switch use the zero entry alone. Therefore $E_I$ suffices for every such sum. This is why there is no extra factor for the difference of two suffix sums in (4).

## 4. Covering the rectangles and checking the sign

The procedure `main` in [compact.cpp](compact.cpp) gives two partitions into overlapping closed intervals in the form $(\mathrm{start},\mathrm{spacing},\mathrm{steps})$. Use `cols,rows` when $m<512$ and `wideX,wideY` otherwise. The column intervals cover $[1.25,173]$ and the row intervals cover $[3,173]$. All their endpoints and step lengths are dyadic. Skip rectangles starting in $b$ at or above the upper endpoint in $a$. Rectangles with equality contain only a diagonal corner of the target region. The neighboring rectangles cover that corner by closure. In each retained rectangle check every coarse vertex with $b-H_b\le a+H_a$, where $H_b,H_a$ denote its spacings. These vertices contain the four vertices of each cell meeting $b\le a$, including vertices lying outside the sorted domain. Interpolation on such cells always uses the same formula, without a change of order.

Use $m_O,m_{O0},m_R,m_{R0},m_S$ for the minima of the five sample scores in Section 2.2 over these vertices. Let $x_\ast=\cos(b_1/N)$ with $b_1$ the rectangle's upper column endpoint. Where the restricted score $m_S$ applies, replace $m_R$ by

$$
\max\big(m_R,\min(m_S,.8m_R+.2m_{R0}+.2\cdot.6557 x_\ast)\big).
\tag{7}
$$

To justify this rule, in the reversed order the approximate mixed sum is affine in $t$ for every fixed direction and suffix with switch. Including the lower bound $x_\ast(1-.6557t)$, it suffices to test endpoints of the weight intervals at $0,.8,1$. On $[0,.8]$ use the unrestricted scores. On $[.8,1]$ use the restricted score at 1 and the unrestricted ones at $.8$. The difference of constants between $.8$ and 1 gives the last term inside (7). This proves the estimate with the inner minimum. The unrestricted estimate remains valid everywhere as well. For values of $m_R$ so improved, taking the worse of this bound and the original $t=0$ endpoint is sufficient. This argument uses a pointwise relaxation. The suffix or direction that attains a minimum may change with $t$.

Let $E_0$ bound the exterior remainder (4) on the rectangle. The code checks the following margin.

$$
\begin{aligned}
\mu={}&.3443 x_\ast-\max\big(
-m_O+E_P+E_T,\ -m_{O0}+E_P+E_T-.6557x_\ast,\\
&\hspace{40mm} -m_R+E_R,\ -m_{R0}+E_R-.6557x_\ast\big)
-\frac{10}{N}A_2-E_I-E_0 .
\tag{8}
\end{aligned}
$$

The original order uses the same linear interpolation in $t$ at $0,1$ and the prefix bounds. By Sections 1–3 the true normalized sum is at least $\mu-.0001$ apart from the arithmetic and analytic allowances. The acceptance threshold is $.002$.

### 4.1 Remainder on the compact region

The routine `Rest::raw` uses the formula in [Section 4 of the exterior proof](../outer/far.md#4-the-remainder). For an angle rectangle $[b_0,b_1]\times[a_0,a_1]$ use

$$
s_0=N\sin(b_0/N)-10^{-8},\quad s_1=N\sin(b_1/N)+10^{-8},
\quad r_0=N\sin(a_0/N)-10^{-8},\quad r_1=N\sin(a_1/N)+10^{-8}.
$$

Thus $s_0\le S\le s_1$, $r_0\le R\le r_1$. As in the exterior proof evaluate decreasing bounds with the lower endpoints. In $U_j^+$ use $y\le\sqrt{1-(r_0/N)^2}$. For $d$ use $s_1/(N^2\sqrt{1-(s_1/N)^2})$, and bound $1/d$ at $s_0$. Distribute $d$ before bounding $d X_i$. In the estimate on $yE_j$ sharpen the second term of $Y_j^+$ to

$$
\frac{r_1}{2jN}\min(\sqrt h,r_1h\log(1/h)).
$$

Indeed the second row component coming from $(1,0)$ has magnitude at most $\sqrt h$ by the Wronskian calculation in [the quarter-square proof](../outer/quarter.md#2-amplitude-bounds). That calculation uses only the energy bound on $Z_{2j}$ and holds for every positive sine. Its logarithmic bound follows by the second-component recurrence starting from zero. Multiply by $v/(2j)$ as in the quarter-square proof.

The two running sums in `raw` implement the ordered costs $\mathcal A_i$ from the exterior proof. The forward traversal in $j$ uses $p>i$ and the backward traversal uses $p<i$. In `Rest::run`, clipping to $b\le a$ retains the target intersection. The values on the diagonal are already controlled by continuity from the strict triangle. If the bound is too large the program splits a rectangle at the midpoint of a longer relative side and takes the larger of the two returned costs. It stops after at most eight levels. The decision to stop or split uses the computed margin only to choose which bounds to try. Acceptance still requires (8).

## 5. Arithmetic allowances

All commands below assume Clang with C++20, binary64 round to nearest, gradual underflow, correctly rounded basic operations and square root, enabled assertions, no contraction or reassociation. The two-lane vector operations use the same arithmetic lane by lane. In each calculation the values under the square roots in `score` are sums of squares. The proof below bounds absolute errors of these vector norms without division by a possibly small norm.

### 5.1 Positive bounds and transfer states

The scalar upper estimates in [remainder.hpp](remainder.hpp) have the same error bounds as [the exterior arithmetic](../outer/far.md#5-finite-arithmetic-and-coverage). In the additional formulas there are no small divisors. Each angle divided by $N$ is between $.6/N$ and $180/N$, and $r_0>2.99$, $s_0>1.24$. In particular all spatial cosines are above $.76$. The positive formulas for the remainder have absolute error below $10^{-6}$ when used in an accepted rectangle. The estimates (1), (2) and the two sums in the `Engine` constructor each include slack greater than $10^{-5}$ in the stated bounds. The signed cubic in (1) has absolute rounding error below $10^{-13}$ by direct substitution, also sufficient after summation. For example the coefficient sum multiplying the negative parts is bounded by $2.905s_1$ with $s_1<.6557$ as in the quarter-square proof, since $C_i/(M-C_i)$ is the corresponding factor there.

The functions `sins,coss` use Taylor polynomials through degrees 29 and 28 at $|z|\le180/258<.7$. The omitted terms have magnitude below $10^{-32}$. Computing the argument and Horner forms gives sine and cosine errors below $4\cdot10^{-15}$ each in absolute value and relative to the corresponding function. To see this, all the nested subtractions have the form $1-u$ with $0\le u\le.246$. At each step a previous relative error is multiplied by at most $.246/.754<.327$. Including the rounded input, its square, the two arithmetic operations in $u$ and the subtraction adds less than $10^{-15}$ in relative error per level, and the final sine multiplication is covered as well. This also justifies the radii padding by $10^{-8}$ above.

In [state.hpp](state.hpp) the forward and backward recurrences are the rotations with a diagonal contraction in the exchange and transfer proofs. Their exact states have norm at most one. For an approximate vector of norm at most $1.01$ the contribution of the two trigonometric input errors has norm below $6\cdot10^{-15}$. The remaining products, sums and diagonal scaling cost less than $4\cdot10^{-15}$ per step by the same unit bound. Thus an error budget of $10^{-14}$ per step is inductive and bounds every state error by

$$
\varepsilon=10^{-10}
$$

since $N\le8190$. Nonzero states are not required for this bound.

### 5.2 Products, comparisons and interpolation

For a signed computation put $V=V_j^+$, $L=L_i$, $T=T_i$ in the notation of Section 3.2. The following table gives pointwise absolute sample bounds and rounding error budgets. For the columns use the triple norm, taking the larger entry over $e=0,\infty$.

| Factor | Absolute sample bound | Error budget |
|---|---:|---:|
| $F_{1j}$ | $V(2L+4)$ | $\varepsilon V(10L+6T)$ |
| $F_{2j}$ | $1.5V(T+180L)$ | $\varepsilon V(1000L+6T)$ |
| $G_{1j}$ | $1$ | $\varepsilon$ |
| $G_{2j}$ | $.51$ | $2\varepsilon$ |

Here $Nu,Nv\ge.55$ and $Nu\le180$. In the first column bound $|H_2/(dG_i)|\le2$ as in Section 3.2, while the coefficient of a state error in $H_2$ is at most $T/.55$. Thus the error on the $Y_2$ factor is at most $\varepsilon(1.1L+2T)$ and on the $Y_1$ factor at most $1.1\varepsilon L$. Multiplication by $p,q$ costs another $\varepsilon(L+2)$ in each product before combining its coefficients. In the second column distribute $xN^2d$ before accumulating error. In particular $N u$ multiplies $H_2/(dG_i)$, giving exactly $xT H_2$. Thus each entry is a sum of terms with coefficients bounded by $T$ and $180L$ acting on transfer components. The relative errors of these coefficients before adding signed terms are below $10^{-13}$, using the relative trigonometric estimates, $\eta_i\ge1/2$, and fewer than 40 basic operations. These estimates give both stated column budgets after applying the triple norm. The second row uses $G_{2j}=(hy/(Nv))(vP_{2j}'/(2j))$. This proves the last error bound.

For each channel sum over $j$ the product error budget, namely the column error times the row magnitude plus the column magnitude times the row error. Summed over both channels the result is below $1.3\cdot 10^{-5}$. Indeed the two column error sums are below $5\cdot10^{-6}$ and $7\cdot10^{-6}$, and the sample bound sums are below $121$ and $18000$. This allows for the products of the small errors and product rounding. Each accumulation has at most 4095 terms. For a signed sum its rounding error is below $10^{-12}$ times the sum of absolute magnitudes by the product bound $(1+2^{-53})^{4095}-1<10^{-12}$.

For the evaluation of a prefix or suffix including these summation roundings one may therefore use $1.4\cdot10^{-5}$ in the triple norm. Each score is Lipschitz with constant at most three in that norm. This follows directly for the exact quadrant score by evaluating the perturbation at a minimizing direction. For its polygon bound use the formula of Section 2.2 or observe that the scalar norm approximation there is the larger of two weighted sums of the magnitudes. The restricted score and the simpler two-coefficient score satisfy the bound by their explicit formulas. A switched suffix uses one ordinary suffix and one difference of two suffixes. Minimum and maximum operations do not accumulate errors over the list of candidates. Hence the error budget on any final sample minimum is below $.0002$. This includes less than $10^{-7}$ for rounding in score evaluation. In particular, for the Euclidean norm in the score, errors in the two inputs propagate by the norm inequality. Rounding of the squared terms, their sum and the square root gives relative error below $10^{-15}$ for normal terms. Any absolute underflow effect in those squares contributes less than $10^{-150}$ after taking a square root. The magnitudes of the inputs are below $10^5$ by the summed bounds.

For (5) the norm costs of the four fine-grid stencil operations defining $M_0,M_1,M_2,M_4$ are at most $1,2,1,1$. Thus each computed error budget for a factor propagates to $M_0$ with multiplier one and to the computed interpolation error with multiplier below five since $2+.5+2.21<5$. The same multipliers apply to the corresponding magnitudes. Rounding in these short stencils is below $10^{-13}$ times the sample bound as each uses fewer than 30 operations with coefficients of magnitude at most one. Hence the two expressions in (6) have propagated errors, after summation over both channels, below $.0005$ each. For example $6^2\cdot1.3\cdot10^{-5}<.00047$. The remaining slack covers the stencil roundings, products and accumulation using the same positive sum bound. More explicitly, a relative cost of $10^{-11}$ on $36(121+.51\cdot18000)$ contributes less than $.000004$. The analytic tails contribute below $.000003$ to either expression by the estimates in Section 3.2, even multiplying by six times the opposite sample bound.

For the correction costs involving $A_{dj}$ the combined multipliers are below $.1$ since $N\ge258$, $G_i\ge3N-3$, $M-B_i\ge N$ and $M-C_j\ge2N-1$. Their errors therefore cost below $.00006$. Together with the error on $E_I$, sample score, trigonometric evaluation, positive remainder bounds and final arithmetic, the entire allowance in (8) is below $.001$. It is enough to prove $\mu\ge .002$ in the program. Even after subtracting the extra $.0001$ in Section 1.2, the normalized determinant is strictly positive.

## 6. Reproduction

Use the compiler and floating-point assumptions in Section 5. The Clang extensions for two-lane vectors and elementwise operations are required. Start in this folder.

1. Build and run the [quarter-square checker](../outer/quarter.cpp) to verify the scalar constants, including the order-dependent bound on `sd`, and the region near the origin.

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off ../outer/quarter.cpp -o quarter
./quarter
~~~

2. Build and run the [exterior checker](../outer/far.cpp). Expect 301,523 intervals and a maximum accepted cost below $.34399$.

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off ../outer/far.cpp -o far
./far
~~~

3. Build and run the [compact checker](compact.cpp) with [state.hpp](state.hpp) and [remainder.hpp](remainder.hpp) in the same folder. The command-line parameters are first order $m$, last order $m$ inclusive and step size.

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off compact.cpp -o compact
./compact 129 4095 1 > compact.log
~~~

The program aborts on a failed comparison. Progress lines record the cumulative number of angle rectangles, a count of inner degrees including vector padding, the least comparison margin so far and a rectangle on which it was attained. The commands use a single core. A short check at selected orders can test the build but does not replace the full calculation.

### 6.1 Replaying checks in exact arithmetic

The optional scripts use Python 3.10 or newer with assertions enabled. They require only the standard library and the existing [moment routines](../../exact.py). Run from this folder after producing the log.

~~~sh
python3 -B constants.py
python3 -B crosscheck.py
python3 -B coverage.py compact.log
~~~

The [scalar checks](constants.py) should print a pass for the terminal coefficients, lower angle cutoffs, interpolation tails and arithmetic allowances. The [moment comparisons](crosscheck.py) recover the tilted projection by applying the divided-difference functional to rational polynomials, then compare (3) with the direct mixed terms. They use 96 combinations of small orders, sample points, weights and orientations, with a freely chosen positive spectral shift. They also check the switch and prefix minima by enumeration for one fixed direction in each case and check 110 polynomial reproduction identities. The [coverage checks](coverage.py) read the four grids from the C++ source, verify exact coverage including the diagonal masks, and sum padded counts at each recorded milestone. These are consistency checks. The sign bound still requires running the C++ programs and the reasoning in Sections 1–5.

### 6.2 Outcome

On arm64 macOS with Apple Clang 21.0.0 the [recorded run](compact.log) covered all 3,967 orders. Its 200,757 rectangles used 138,224,367,104 inner index positions including padding. The smallest margin printed was $.0040166375$, on the rectangle with $m=708$ and both lower angles equal to 4. The run took about 19 minutes on one core. All three optional checks passed with Python 3.13.5.

Thus every rectangle passed the $.002$ comparison in (8). Any triple in this region would force the [normalized projection](../../oddshift/projection.md#1-the-exact-determinant-at-a-joint-node) to vanish. The strict lower bound in Section 5 contradicts that equation. Together with the quarter-square and exterior estimates and Lemma 1, this excludes triples for the whole interval $0<t<1$. By [continuation](../../../path.md#4-continuation-of-the-nodes-and-weights) and the [reduction to two rows](../../exchange.md#1-from-the-original-question-to-two-even-rows), the starting rule covers $t=0$ and the limit covers $t=1$. The square attains the optimum for both stated total degrees and every directional weight. This calculation treats only odd half-degrees in the range stated at the start.

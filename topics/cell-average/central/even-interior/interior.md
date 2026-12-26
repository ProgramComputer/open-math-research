# A projected weight test for the even interior

Partial theorem for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/review.md) passed after corrections. No Lean or Rocq coverage.

**Theorem 1.** For every even $18\le n\le30$, every directional weight $-1\le\theta\le1$, and both total degrees $2n,2n+1$, a square attains the optimum in [Cui, Ding and Wu, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The proof uses a numerical certificate with the assumptions in Section 4.

We use the [continuation](../path.md) with the new coefficient $e$ from [the horizontal argument](../effective-even/horizontal.md). The [horizontal](../effective-even/finite.md) and [vertical](../effective-even/vertical-finite.md) theorems exclude the axes. The remaining danger is that at a common zero of the two node equations off the axes, the weight determinant vanishes. We replace this determinant by a rational function without singularities anywhere in the square. The replacement needs to agree with a multiple of the determinant only on the common zeros. That freedom lets us correct three large terms elsewhere. An angular sampling lemma then certifies the sign over the full square and the full continuum of directional weights.

## 1. Projecting the two divided differences

Use [the matrix formula](../even-axis/matrix.md), with its notation throughout. It is an identity for arbitrary $e$ by the calculation there. Set $N=n+1$, $n=2m$, and $u^2=1-s^2$, $v^2=1-r^2$ at the reflected point $0<s,r<1$. Write

$$
l=g(r)/r,\qquad \lambda=1-ehv^2,\qquad F=f(s).
$$

At common zeros $Q(s,r)=0$ and $l=F$. The variable $l$ is a polynomial in $r$, since $g$ is odd. Here and below, the symbols $U,V$ denote the shifted divided differences in the first and second variables respectively. Choose the second Legendre solution with $Z_0=0$ at the evaluation point in each variable. Its derivative still uses the shift held constant, so $u^2 Z_0'(s)=1$.

We want complementary functionals evaluating the top derivatives without oscillation. Put $p=P_N(s)$ and

$$
\Phi(b_0)=-pU(b_0)-u^2 Z_N(s)b_0(s).
$$

The argument $b_0$ here is any polynomial in the first variable. For a polynomial $b_1$ in the second variable define

$$
\Psi(b_1)=-r[\beta V(b_1)+\gamma v^2 b_1(r)].
$$

For $1/4<t\le1$ use $\ell=d/N^2$, $D=t r^2+\ell d v^2$ and

$$
\beta=(rP_N(r)-\ell v^2 P_N'(r))/D,\qquad
\gamma=(rZ_N(r)-\ell v^2 Z_N'(r))/D .
$$

For $0<t\le1/4$ use $\beta=-P_N'(r)/d$, $\gamma=-Z_N'(r)/d$. This avoids a denominator that can become small as $t\to0$. At $r=1$ only the product $v^2\gamma$ is needed. All quantities multiplying the divided differences or values thus extend continuously. The coefficient $d$ is strictly positive as $z\ge C_m+t$.

**Lemma 2.** Write $X=\Phi(f)$. Then $\Psi(g)=r$ and

$$
\begin{aligned}
X&=(1-e)X_0+e(1-hv^2)X_2,\\
X_0&=1+\delta u^2/N,\\
X_2&=X_0+\frac{\zeta u^2(2n-1)}{N(n-1)}\left(\frac{2n+1}{n}s^2-1\right).
\end{aligned}
$$

At every common zero with zero determinant,

$$
A+XB-FP+p\beta E=0,\quad
A=(\Phi\otimes\mathrm{ev}_r)Q,\quad
B=(\mathrm{ev}_s\otimes\Psi)Q,\quad P=(\Phi\otimes\Psi)Q,
\tag{1}
$$

where $E$ is the low-degree correction (3) of the matrix formula.

**Proof.** The Wronskian $(1-x^2)(P_N Z_N'-Z_N P_N')=1$ and the formula for $V(g)$ give $-\beta V(g)-\gamma v^2 g(r)=1$ in both cases. Also

$$
\Phi(D_n)=1-p s\delta/z,\qquad
\Phi(P_n)=u^2/N+asp,
$$

since $P_N Z_{N-1}-Z_N P_{N-1}=1/N$. This gives $X_0=\Phi(f_0)$. Use $f_2-f_0=\zeta(P_{n-2}-P_n)$ and the two neighboring recurrences at $n,n-1$ to obtain $X_2=\Phi(f_2)$.

For (1) first take $p\beta\ne0$. In (2) of the matrix formula shift $U$ to $-\Phi/p$ and $V$ to $-\Psi/(r\beta)$. These changes add multiples of point evaluation, which leave the formula invariant at common zeros. Using $\Psi(g)=r$ and $g(r)=rF$, multiplication by $p\beta$ gives exactly (1). The same identity holds when a multiplier vanishes. Indeed for any four scalars replacing $p,Z_N(s),\beta,\gamma$, expansion at a common zero gives the same scaled determinant if the coefficient of $A$ on the left is replaced by $-\beta V(g)-\gamma v^2 g(r)$. This is a polynomial identity in the four scalars by the argument for nonzero $p,\beta$. Specialize to the displayed choices. No nonvanishing of $X$ is needed.

## 2. Extending away from the common zeros

The expression in (1) can have either sign away from the node equations. Near $r=1$ use the expansion of $Q$ in rows indexed in the first variable. Terms with small row index contain a large multiple of the top wave in $r$. We subtract that multiple of the second node equation. Near $s=1$ use the other expansion. Close to the horizontal axis we also subtract a multiple of $l-F+\lambda Q(s,r)$, whose large first-variable derivative terms nearly cancel.

Use the coefficients $p_i,p_i'$ of [the two expansions (3)](../even-axis/localize.md#2-two-expansions-of-the-kernel). For $j=m-i$ put

$$
C_\ast=\sum_{i=0}^{m-1}\frac{p_i\Phi(D_{2i})}{z-t C_j},
\qquad
A_\ast=\sum_{i=0}^{m-1}\frac{p_i'\Psi(D_{2i})}{z-C_j}.
$$

In $A_\ast$ the coefficient at $i=0$ simplifies to $(2n+1)/\zeta$. With $\rho=\delta(z-t)/(d(z-1))$ define

$$
\begin{aligned}
T&=A+X B+p\beta E,\qquad \Delta=l-F,\\
H&=\lambda(T-FP-C_\ast\Delta),\\
J&=\lambda\left(T-lP-\frac{4\rho\Phi(1)(\Delta+\lambda Q(s,r))}{(t+d+\rho)(4+n^2r^2)}\right)+X A_\ast\Delta,\\
w_1&=(u^2+1/n^2)r^2,\qquad w_2=v^2+1/n^2,\qquad
R=\frac{w_1 H+w_2 J}{w_1+w_2}.
\end{aligned}
\tag{2}
$$

The last blend suppresses the unwanted formula near either side. The $1/n^2$ terms keep the denominator positive at the corner. These choices are motivated by the two leading-wave expansions, but the implication is exact. **At a simultaneous zero, (1) and $\Delta=Q(s,r)=0$ force $H=J=R=0$.** This remains true even if the two terms in the blend have large opposite signs elsewhere.

We check $R>0$ on the full square, with no restriction to nodes.


## 3. Sampling with positive denominators

The denominator of (2) varies rapidly near the boundary. Sampling the numerator alone would give a poor ratio of its largest value to its smallest. We give the angular estimate used to sample the quotient directly.

**Lemma 3.** Let $W$ be real on the circle, with a real trigonometric numerator of degree at most $k$ and a product of $j$ positive denominators $a_i\cos^2 x+b_i\sin^2 x$, where $a_i,b_i>0$, $2j\le k$ and $k>0$. Put

$$
L=k-2j+2\sum_i\sqrt{\max(a_i/b_i,b_i/a_i)} .
$$

If a grid has a point within angular distance $\pi/(2pL)$ of every point of the circle, with $p>1$, then

$$
\max_{\mathrm{grid}}|W|\ \ge\cos(\pi/(2p))\max |W|.
$$

**Proof.** Write $z_0=\exp(ix)$. Each denominator is a constant times $|1-\alpha_i z_0^2|^2$, where $\alpha_i=(\sqrt{b_i}-\sqrt{a_i})/(\sqrt{b_i}+\sqrt{a_i})$. The rational function

$$
z_0^{k-2j}\prod_i\frac{z_0^2-\alpha_i}{1-\alpha_i z_0^2}
$$

has modulus one. Its phase $\varphi$ increases by $2\pi k$ around the circle. By logarithmic differentiation its derivative is

$$
k-2j+\sum_i\frac{2(1-\alpha_i^2)}{|1-\alpha_i z_0^2|^2}\in(0,L].
$$

Every $\cos(\varphi+c)$ has the same allowed denominator and a trigonometric numerator of degree at most $k$, by multiplication by the conjugate denominator.

Normalize $W$ by dividing by any $M>\max|W|$, and call the result $w$. Then $|(\arccos w)'|\le\varphi'$. Otherwise at a point of violation choose $c$ so $\cos(\varphi+c)$ agrees with $w$ and has derivative of the same sign there. The derivative of $w$ has greater magnitude. Between each pair of consecutive extrema of this cosine, the difference has opposite signs at the two ends. In the interval containing the chosen point its crossing has the opposite orientation to these signs, so there are at least three distinct zeros there. This gives more than $2k$ zeros of a nonzero trigonometric numerator of degree at most $k$, a contradiction. Apply the derivative bound starting at an absolute maximum, changing sign if necessary. Let $M$ decrease to $\max|W|$ to conclude. The zero function is immediate.

**Lemma 4.** For fixed $t$ and any real $c$, substitute $s=\cos x,r=\cos y$ in $R-c$. We may use Lemma 3 with upper bounds $4n+10$ and $7n+22$ on $L$ in the respective variables for $18\le n\le30$.

**Proof.** Use the denominator

$$
(w_1+w_2)(4+n^2r^2)D
$$

with $D=1$ in the derivative-only case $t\le1/4$. All factors are positive. For the numerator we give explicit degree bounds. In a single coordinate $P_j$ has degree $j$ and $Z_j$, shifted to start at zero, has degree at most $j-1$. The difference $P_N Z_j-Z_N P_j$ for $j<N$ has degree at most $N-j-1$ by the recurrence in $N$ starting at $N=j,j+1$, with initial values 0 and $1/(j+1)$. Thus for even $j\le n$,

$$
\Phi(P_j)=u^2(P_N Z_j-Z_N P_j)+asp
$$

has degree at most $n+2$. For the second coordinate set

$$
L_j=v^2(P_N Z_j-Z_N P_j),\qquad
J_j=r v^2(Z_N' P_j-P_N' Z_j)
$$

evaluated at $r$. Here $J_j$ has degree at most $n+2$, by $v^2 P_N'=N(P_{N-1}-r P_N)$ and the analogous identity for $Z_N$. Hence

$$
D\Psi(P_j)=r^2(L_j+brP_N)+\ell v^2(J_j-br^2 P_N')
$$

has degree at most $n+4$. In the derivative-only case just use $(J_j-br^2P_N')/d$. These same bounds apply to each $D_{2i}$ in either variable by its even Legendre expansion. In particular the projected entries have no endpoint singularities.

After clearing $D$, the bounds in $(s,r)$ for $A,B,P$ are $(n+2,n+4)$, and $X,F,E$ have bounds $(4,2),(n,2),(n+1,4)$ before clearing. For $E$ the first bound $n+1$ dominates the degree three term. The product $p\beta E$ after clearing has bounds $(2n+2,n+6)$. Also $C_\ast$ has degree at most $n+2$ in $s$ and $DA_\ast$ has degree at most $n+4$ in $r$. Substitution in (2), including the factors of the blend and the denominator $4+n^2 r^2$, gives upper bounds $2n+8,2n+14$ for the two numerator degrees, also after subtracting the constant $c$.

The square root of the endpoint ratio of $w_1+w_2$ in either variable is at most $n+1$. For $4+n^2r^2$ the analogous bound is $1+n/2$. For $D$ when present, we need to bound $d/(N\sqrt t)$ and its reciprocal. We have $1\le d\le M$ by $M+t\le z\le(1+t)M$. For the upper bound apply the endpoint estimate in each coordinate separately. On either parity the reproducer for evaluation at 1 through degree $n$ has squared norm at most $M$, and endpoint averaging removes the cross term. Hence the two square roots for $D$ are at most $n+2$ in the given range. Substitution gives Lemma 4.

Use $p=3,4,7$ and take $p(4n+10)/2$ and $p(7n+22)/2$ equal subintervals of $[0,\pi/2]$ in the two angles. The function is even in $s,r$ by the displayed formulas, so reflection gives the required grid on the circles. Applying Lemma 3 in succession gives

$$
\cos^2(\pi/(2p))\max |R-c|\le \max_{\mathrm{grid}} |R-c|.
$$

If the grid lies in $[l_0,h_0]$ with $l_0>0$, use $c=(h_0+l_0)/2$. Positivity everywhere follows if $(h_0-l_0)/(h_0+l_0)<\cos^2(\pi/(2p))$. For $p=3,4,7$ respectively, ratios $h_0/l_0$ at most $6.1,11.6,35.1$ suffice, as follows from the half-angle formula and $\cos x\ge 1-x^2/2$ for the last comparison.


## 4. Reproducible certificate

The [checker](check.cpp) uses the spectral root, projected formulas and Lemma 4.

### Spectral level

Write $z=M+tH_0$ where $M=C_m$. The [secular equation](../even-axis/horizontal.md#1-the-two-competing-oscillations) after separating the two ends is

$$
\frac{tM}{(z-1)d}+
\frac{z(4m+1)}{H_0\zeta(z-t)}
+\sum_{i=1}^{m-1}\frac{tz(4i+1)C_{m-i}}{(z-C_i)(z-C_{i-1})(z-tC_{m-i})}=1.
$$

At $t>0$ the left side decreases strictly in $H_0>0$, by pairing each numerator $z$ with a factor $z-c$ for $c\ge0$. The root is nondecreasing in $t$ since $z$ is a maximum of affine functions and $z(0)=M$. At $t=0$ the continuous limit is 1 by the equation and $1\le H_0\le M$.

The routine `root` makes 38 bisections on $[1/2,7]$ to propose a narrow interval. Only the two final sign checks are used for certification. The dyadic endpoints are exact before outward enlargement by $10^{-8}$. The stored midpoint with radius $10^{-7}$ covers both sign-test inputs including their rounding. On each weight interval `cover` combines the two midpoint estimates with this allowance. The program begins with 64 pieces so that $1/4$ is a boundary. Subdivision continues until the spatial test succeeds. Its prefilter and choice of grid affect only efficiency. All endpoints and bisections in $t$ are exact dyadics with depth below 31.

The sign checks at $t=1$ give $H_0<7.1$ throughout. Thus $\delta<7.1$, $\zeta\ge37$, $1-6b>.96$, $K>4$, $1+a<1.01$ and $(z-t)/(z-1)<1.01$ here. The formula for $e$ gives $0\le e<1$ with $e(0)=0$. It is analytic along the path before $t=1$. Hence [Lemma 2 on the modified polynomial](../bend/bend.md#1-restoring-one-degree-of-freedom) preserves the boundary and annihilation conditions and the initial nodes are unchanged.

### Spatial calculation

Use the first expansion of $Q$ in [equation (3)](../even-axis/localize.md#2-two-expansions-of-the-kernel). In `Right`, `L[i]` and `Y[i]` give its coefficient of $D_{2i}(x)$ evaluated at $r$ and under $\Psi$. For $i=m$ the coefficient is 1. With $j=m-i$ the other coefficients are $p_i(P_{2j}+tD_{2j}/(z-tC_j))$. In `Left`, `Phi[i]` is $\Phi(D_{2i})$. These arrays give the four contractions in `val`, while `pc` and `ap` give $C_\ast$ and $A_\ast$. For $P_N(r)/r$ use the odd recurrence divided by $r$, starting with $P_1(r)/r=1$. This includes the axes without division by zero.

The three grids use the interval counts of Section 3. Each accepted interval has computed minimum lower bound at least $.001$ and maximum upper bound less than $6,11.5,35$ times that minimum for $p=3,4,7$ respectively. The spare $.1$ in Lemma 4 covers rounding in forming endpoints and comparing bounds. Hence every accepted interval gives positivity throughout the spatial domain.


### Arithmetic

The arithmetic requires IEEE binary64 round-to-nearest, gradual underflow, no reassociation, no contraction and active assertions. The `Ball` operations use the [odd-order padding rule](../odd-exchange/exchange.md#63-implementation-and-arithmetic). For inputs $(a,r),(b,s)$ the unrounded radii are $r+s$ for a sum or difference, $r(|b|+s)+|a|s$ for multiplication, and $(r+|a/b|s)/(b-s)$ for division. The midpoint $x$ and radius estimate $q$ give the stored radius

$$
(q+4\cdot10^{-16}|x|)(1+10^{-12})+10^{-280}.
$$

Division checks require $b>10^{-6}$ and $b>2s$. Centers and radii from each padded operation are below $10^{24}$ in magnitude. The midpoint allowance covers relative rounding by $2^{-52}$. Positive radius calculations, including replacement of $a/b$ by its computed value and the subtraction in the denominator, need fewer than 20 relative rounding factors. For absolute subnormal errors allow $10^{-307}$ per operation. In products a radius input sum error is multiplied by at most $10^{24}$. In quotients the center error is multiplied by $s/(b-s)<1$, and numerator errors are amplified by at most $2\cdot10^6$. The denominator subtraction is normal. Thus all such losses fit the additive padding. The cosine uses the degree-30 Taylor polynomial at zero on $[0,\pi/2]$ with the same ball about $\pi$ as in the odd proof. The remainder is below $1.571^{32}/32!<10^{-26}$.

To avoid magnifying widths at every Legendre step, `Geometry` bounds the defect of the recurrence evaluated at the two previous stored centers. It does this for $P$ and $Z$, starting with $(1,x)$ and $(0,-1)$ respectively. An error inserted at index $i$ contributes at most $j-i+1$ times its size at index $j\ge i$. To see this, start with an isolated unit error at $i$ and zero preceding term. A homogeneous error sequence $a_j$ satisfies, with $v=\sqrt{1-x^2}$,

$$
\binom{a_{j+1}}{(a_j-xa_{j+1})/v}
=\begin{pmatrix}x&-v\\
v&x\end{pmatrix}
\begin{pmatrix}1&0\\
0&j/(j+1)\end{pmatrix}
\binom{a_j}{(a_{j-1}-xa_j)/v}.
$$

Its norm starts at $1/v$ and cannot grow. The first row gives $|a_{j+1}|\le|a_j|+1$. Continuity gives the endpoint estimate. By superposition the double prefix sum of the defect radii bounds the accumulated error. The two positive sums have at most $2N$ rounding factors per term, covered by a multiplier $1.00000001$ and an extra $10^{-250}$. The remaining entries use $D_{2i}=\sum_{j\le i}(4j+1)P_{2j}$ and $v^2Z_N'=r+v^2\sum_{j\le m}(4j+1)Z_{2j}$.


### Reproduction

Use Clang supporting C++17. From this folder run

```sh
for n in 18 20 22 24 26 28 30
do
    clang++ -std=c++17 -O3 -ffp-contract=off -DORDER=$n check.cpp -o check-run || exit 1
    ./check-run || exit 1
done
```

Each run must reach `through=64/64` and print `PASS`. I used Apple Clang 21.0.0 on arm64. Visits include points used to reject a proposed weight interval before subdividing it.

| $n$ | Accepted intervals | Intervals tried | Point visits |
|---:|---:|---:|---:|
| 18 | 640 | 1216 | 32738493 |
| 20 | 772 | 1480 | 46669578 |
| 22 | 917 | 1770 | 65038486 |
| 24 | 1039 | 2014 | 80436315 |
| 26 | 1234 | 2404 | 114490874 |
| 28 | 1472 | 2880 | 171120774 |
| 30 | 1624 | 3184 | 222050899 |

**Conclusion.** Positivity in (2) excludes every off-axis triple by Lemma 2. Together with the two axis theorems, [continuation](../path.md) gives a nonnegative integration rule for the residual through degree $2n+1$, using the limiting rule at $t=1$. Every nonnegative test consequently has ratio in [Lemma 3.20](https://arxiv.org/pdf/2212.05045v1#page=16) at least $1/((1+|\theta|)z)$, with infinite ratio if the denominator vanishes. The maximizing square has positive denominator and attains equality. This proves Theorem 1 under the stated arithmetic assumptions. It gives no cutoff for the [asymptotic argument](../even-axis/limit.md).

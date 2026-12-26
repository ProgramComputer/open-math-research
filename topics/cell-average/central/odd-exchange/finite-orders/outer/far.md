# A compact angular reduction for the remaining finite odd orders

**Lemma.** Let $129\le m\le4095$, $0<t<1$, $N=2m$, $M=m(2m+1)$. At a triple of the odd continuation sort the coordinates as in the [exchange proof](../../exchange.md), with $x\ge y\ge0$. Write

$$
u=\sqrt{1-x^2},\quad v=\sqrt{1-y^2},\quad S=Nu,\quad R=Nv .
$$

Then $0<S\le R<160$. In particular the scaled angles $b=N\arccos x$, $a=N\arccos y$ satisfy $0<b\le a<173$. The angles remaining after this lemma require a separate argument. The argument uses the arithmetic assumptions in Section 5. [Independent agent-assisted review](../review/README.md) passed under the stated assumptions. No Lean or Rocq coverage.

Use the [quarter-square lemma](quarter.md) to assume $x>.25$, so that $S<.96825N$. The earlier [angular localization](../../angular/uniform.md) gives $S<1024$. Positivity of $S$ follows because a triple is an interior point. Assume $R\ge160$. We use the aligned projection on the first coordinate and no tilt on the second. In the two leading sums the same two-dimensional vector occurs in perpendicular projections. Combining the sums before taking absolute values gives a square root of a sum of squares. A similar determinant bound saves a factor of two in the remainder away from the endpoints. Near the endpoint $S=0$ a discrete telescope works better.

## 1. Scalar constants

Here $\sigma=(z-M)/t$ is the quantity denoted by $h$ in the quarter-square proof. In the original order use its $\Sigma_1,\Sigma_2$. With $t_\ast=1$ the routine [quarter.cpp](quarter.cpp) checks $s_1,s_2<.6557$. Hence

$$
1\le\sigma<2.905,\qquad 1/\sigma>.3443,\qquad V_m/(t\sigma)>.3443 .
$$

We bound $V_m/t$ more closely by using the finite differences of the two endpoint sums, as in the ordered odd estimate. Put $f_i(w)=C_i/(z-w C_i)$, $g_i(w)=B_i/(z-w B_i)$, $e_i=g_i-f_i-g_0$ and let $\Delta$ be the backward difference on indices. With $i,j>0$ and $i+j=m$,

$$
\begin{aligned}
\Sigma_1/t&=\sum f_i(1)\Delta g_j(t)=\sum\Delta f_i(1)(g_j(t)-g_0(t)),\\
\Sigma_2/(t(1-t/z))&=\sum f_j(t)\Delta g_i(1)=\sum\Delta f_j(t)(g_i(1)-g_0(1)).
\end{aligned}
$$

These equalities follow by expanding a difference and shifting its index. The contributions with $f$ in place of $g-g_0$ agree by the same identity. For $0\le w\le1$,

$$
\begin{aligned}
\Delta f_i(w)&\le F_i^+=\frac{M(4i-1)}{(M-C_i)(M-C_{i-1})},\\
\frac{e_i(w)}{\Delta f_i(w)}&=\frac{2i+1}{4i-1}\frac{z-w C_{i-1}}{z-w B_i}-\frac{g_0(w)}{\Delta f_i(w)}\in[1/2,1/2+d_i],\\
d_i&=\frac{2i+1}{4i-1}\frac{M-C_{i-1}}{M-B_i}-\frac12-
\frac{(M-C_i)(M-C_{i-1})}{M^2(4i-1)} .
\end{aligned}
$$

Indeed $g_0/\Delta f_i$ lies between the last subtracted term and $1.001/(4i-1)$ by direct substitution. Subtracting the shared half in both sums bounds either sign of their difference by $\sum F_i^+ F_j^+ d_i$. The variable `sd` in [quarter.cpp](quarter.cpp) checks that this is below both $.0085$ and $1.1/m$. The second bound improves the estimate on large orders. Restoring the factor $1-t/z$ now gives $|\Sigma_1-\Sigma_2|<.0085+1/M$. Since $0\le(z-t)/M-1\le2/M$, $0\le(z-t)/(z-1)-1\le1/(M-1)$, the scalar formulas yield

$$
|V_m/t-1|\le 2.905(.0085+3/M+1/(M-1))<.0252 .
$$

After sorting the axes let $w_X,w_Y$ be their weights from $1,t$, so $w_X w_Y=t$. As in [the odd projection](../../oddshift/projection.md), $F_X,F_Y$ denote the terminal derivative coefficients and $\ell_X,\ell_Y$ their terminal value coefficients. For either axis $Z$ put

$$
D_Z=z/w_Z-M,\quad
r_Z=\frac{NF_Z+\ell_Z}{w_Z(N+D_Z)}
=\frac{F_Z}{w_Z}(1-\xi_Z),\qquad
\xi_Z=\frac{D_Z-\ell_Z/F_Z}{N+D_Z}.
$$

Here $r_Z$ denotes the normalized coefficient, not the gap in the cited proof. On the plain axis $F_Z=1$ and $\xi_Z=(z-M)/(N+z-M)$. On the modified axis $D_Z-\ell_Z/F_Z=\gamma/((z-1)F_Z)$ and $t(N+D_Z)\ge N$. Thus $0\le\xi_Z\le.0116$, $1/r_X<1.04$ and $\beta=r_Y/r_X<1.043$.

## 2. A perpendicular pair on the column

Take the [tilted projection (2)](../../oddshift/projection.md#1-the-exact-determinant-at-a-joint-node) with $\tau_X=D_X u^2/(N^2 x^2)$, $\tau_Y=0$. Use its $D_i,E_j,W_i',U_j$ and let $r=m-p$, $j=m-i$, $h=j/m$, $l=i/m$. All sums in this argument use inner indices. Set

$$
d=\frac{u}{Nx},\quad k=D_X d,\quad c=(1+k^2)^{-1/2},\quad s=kc,\quad
n=(c,s),\quad n^\perp=(-s,c).
$$

Write $H_i,Q_i$ for the two rows of the backward transfer from degree $N$ to $2i$ in the state $\left(\Theta,-xJ/u\right)$. Each is a row of length two. Define

$$
G_i=M-B_{i-1},\qquad
Z_i=\frac{H_i}{d(D_X+G_i)}
+\left(1-\frac{2i}{D_X+G_i}\right)\frac{Q_i}{l}.
$$

Put $p_\ast=P_N(x)$, $q_\ast=uP_N'(x)/N$. The exact formulas of [projection (3)](../../oddshift/projection.md#2-matching-the-terminal-vectors) give

$$
D_i=\frac d c Z_i n^T,\qquad
W_i'=(cp_\ast-s q_\ast) Z_i(n^\perp)^T .
$$

Indeed the normalized direction of the terminal row is $n$, while the terminal vector for the corrected entry is $(cp_\ast-s q_\ast) n^\perp$. The coefficient of $H_i$ in $Z_i$ is $Nx/(u(D_X+G_i))$. This verifies both formulas including their normalization.

Multiply projection (2) by $F_Y/(w_Y\sigma)$. Since $H=F_Y$, $A_\ast=w_X r_X/c^2$ and the quantity called $dE_m$ there is $w_Yr_Y$, the constant now exceeds $.3443$ and the mixed term is

$$
\frac{z-t}M\sum K_j\left[
w_X W_i'\Theta_j^y+
w_Y\beta d c (Z_i n^T) S_j(y)\right],\quad
K_j=\frac{M(4i+1)}{(z-w_Y C_j)(z-w_X B_i)}\le V_j^+=\frac{M(4i+1)}{(M-C_j)(M-B_i)} .
\tag{1}
$$

In particular $V_j=t\sigma(z-t)K_j/M$. Below, all leading costs omit the common factor $(z-t)/M<1.001$ until the final comparison.

### 2.1 Pointwise estimates

Use the [transfer bounds](../../../explicit/sharpen/mixed.md#1-transfer-and-derivative-estimates) with either radius $A>0$. Write

$$
T(A,q)=\min(1,\sqrt{q+3.336/A}),\quad
\tau(A)=\begin{cases}2.5&A<1,\\
\sqrt{(2A+1)/(2A-1)}&A\ge1,\end{cases}
\quad \nu(A)=\min(1,.8\tau(A)/\sqrt A).
$$

The transfer to $qN\ge1$ has norm at most $T(A,q)$ and its second row has norm at most $\tau(A)\sqrt q$. For the first statement use the squared bounds $q+2/A$ and $(10/3)/A$ in the cited proof before its last relaxation. The ordinary terminal vector has norm at most $\nu(A)$ by the [regular energy estimate](../../../explicit/transfer.md#2-the-usual-solutions). Put $T_a=T(R,h)$, $T_b=T(S,l)$ and

$$
q_b=\min(\tau(S)/\sqrt l,1+S\log(1/l)).
$$

This bounds $|Q_i|/l$, since the second-component recurrence divided by the degree adds at most $u/k$ at a step from degree $k$ and $\sum_{k>2i}^N 1/k\le\log(1/l)$.

Write $K=1/G_i$, $J=1/G_j$, $\eta=1-2iK$. The vector $Z_i$ is a convex combination of $Q_i/l$ and $KH_i/d+\eta Q_i/l$. The second vector may be bounded by applying the transfer norm to both coefficients together. Thus

$$
|Z_i|\le X_i=\max\left(q_b,\min\left(KT_b/d+\eta q_b, T_b\sqrt{(K/d)^2+(\eta/l)^2}\right)\right).
$$

Set $W_i^+=\min(X_i,1.17 S\log(1/l))$. Then $|W_i'|\le \nu(S) W_i^+$. For the second bound use [projection (4)](../../oddshift/projection.md#2-matching-the-terminal-vectors), dropping the gap ratio, using $1+1/(4p-2)<1.17$ for $p\ge2$, and summing $1/p$.

At $y$ use

$$
\begin{aligned}
D_j^+&=\min\left(C_j,.97\sqrt{(2j+1)/v^3}, N T_a\nu(R)/v\right),\\
Y_j^+&=J T_a+\min(T_a,\tau(R)\sqrt h)/(2j),\\
U_j^+&=\min(1,.8/\sqrt{hR})+J y D_j^+ .
\end{aligned}
$$

These bound $|P_{2j}'(y)|$, $|yE_j|$ and $|U_j(y)|$. For the derivative use the expansion bound $C_j$ and the [even-index energy estimate](../../oddshift/remainder.md#1-elementary-bounds). In the latter estimate retain the radius in place of the angle. Explicitly the derivative bound after multiplying by $v^{3/2}/\sqrt{2j+1}$ is at most $\sqrt{(2/\pi)(1+1/(4j(2j+1)v^2))}<.91$ when $2jv\ge1.35$. Otherwise $C_j$ gives $1.35^{3/2}\sqrt{1.5}/2<.97$. The third bound follows by propagating the regular vector backward from degree $N$ to $2j$. The corresponding forward matrix on values and normalized derivatives has determinant $h$ and norm at most $T_a$, so its inverse has norm at most $T_a/h$. Use (4) of the exchange proof for $Y_j^+$ and the column formula for $U_j^+$. The product $yE_j$ is continuous at $y=0$, so the same estimate covers that endpoint.

### 2.2 The direct bound

Since $n,n^\perp$ are orthogonal, the magnitude of (1) before its common factor is bounded by

$$
\sum V_j^+ \min\left(
\nu(S) W_i^+ T_a + 1.043 d X_i y D_j^+,\quad
X_i\sqrt{(\nu(S) T_a)^2+(1.043 d y D_j^+)^2}\right).
\tag{2}
$$

The second alternative applies Cauchy–Schwarz on the two projections of $Z_i$. It retains both leading products without paying the sum of their individual absolute bounds.

## 3. Telescoping the first mixed term

The zero row tilt also permits a direct telescope. In the [backward transfer](../../../explicit/transfer.md#1-propagation), choose the linear combination $p_k$ of Legendre solutions whose state $(v^2p_N',Nv p_N)$ is $(1,0)$. It exists by the Wronskian. For $1\le j<m$ put

$$
\lambda_j=2j(2j+1)/(4j+1),\quad
c_j=K_j\lambda_j,\quad c_j^+=V_j^+\lambda_j,\quad
\pi_j=\sqrt{N/(2j+1)} .
$$

Then $\Theta_j^y=\lambda_j(p_{2j-1}-p_{2j+1})$ and $|p_{2j+1}|\le \tau(R)\pi_j/R$ also for $j=0$. Let $g_i=D_X+G_i$. For $i\ge2$ set

$$
b_j=\frac{4i-3}{4i+1}\frac{\lambda_{j+1}}{\lambda_j},\qquad
e_j=\max\left(1-b_j\frac{M-B_i}{M-B_{i-2}},\ b_j\frac{M-C_j}{M-C_{j+1}}-1\right).
$$

These give $|c_{j+1}g_i/g_{i-1}-c_j|\le c_j^+ e_j$, since the ratio is

$$
b_j\frac{z-w_Y C_j}{z-w_Y C_{j+1}}\frac{z-w_X B_i}{z-w_X B_{i-2}}
$$

and each gap ratio is between one and its endpoint value at unit weight and $z=M$. Also

$$
|W_{i-1}'-(g_i/g_{i-1}) W_i'|\le
\nu(S)\Delta_i,\qquad
\Delta_i=\frac S i\left(1+\frac1{4i-2}\right)T_b
$$

by keeping just the first step of projection (4) cited above. Thus for every $1\le J_0<m$, telescoping through $J_0$ bounds the first mixed sum by

$$
\nu(S)\left[
\frac{\tau(R)}R\left(
c_1^+\pi_0 W_{m-1}^+ + c_{J_0}^+\pi_{J_0} W_{m-J_0}^+
+\sum_{j<J_0}\pi_j(c_j^+e_jW_i^++c_{j+1}^+\Delta_i)
\right)+\sum_{j>J_0} V_j^+ W_i^+ T_a\right] .
\tag{3}
$$

The term multiplying each intervening $p_{2j+1}$ is $c_{j+1}W_{i-1}'-c_j W_i'$. Adding and subtracting $c_{j+1}(g_i/g_{i-1})W_i'$ gives the displayed two costs. A forward prefix followed by a backward suffix suffices to take the minimum over all $J_0$. Add $\sum 1.043 V_j^+ d X_i y D_j^+$ for the other mixed sum and take the smaller of this combined estimate and (2).

## 4. The remainder

For $1\le i<m$ put

$$
\begin{aligned}
I_i&=\frac{M(4i+1)(4j+1)}{(M-B_i)(M-B_j)},\qquad a_i=\frac{2 C_i}{(4i+1)(M-C_i)},\\
b_i^\ast&=\frac1{2(4j+1)}-\frac1{2(4i+1)},\qquad
r_i^+= I_i\max(|b_i^\ast+a_j|,|b_i^\ast-a_i|).
\end{aligned}
$$

The expanded expression in [angular Lemma 2](../../angular/uniform.md#1-coefficients-and-choice-of-projection) gives $|R_i|\le t\sigma(z-t)r_i^+/M$. Indeed the two terms in its difference beyond $b_i^\ast$ are nonnegative and bounded by $a_i,a_j$.

From the perpendicular formulas we obtain

$$
|D_i W_p'-W_i'D_p|\le\frac d c\nu(S)
\min(X_iX_p,X_iW_p^++W_i^+ X_p).
$$

The first bound uses the absolute determinant of the two row vectors $Z_i,Z_p$. For the second bound use the two products separately. Define a cost for a nonnegative sequence $L_p$ supported on any set of inner indices by

$$
\mathcal A_i(L)=\min\left(
d X_i\sum L_p X_p,\ d X_i\sum L_p W_p^++W_i^+\sum L_p d X_p\right).
$$

For each fixed $i$ write $L_p^{>}=V_{m-p}^+ T(R,(m-p)/m)$ on $p<i$ and $L_p^{<}=V_{m-p}^+ D_{m-p}^+$ on $p>i$, with zero elsewhere. Then the normalized remainder is bounded by

$$
\begin{aligned}
&1.05\nu(R)\left(1/M+(u/x)T(S,1/N)\right)+1.08\sum r_i^+ U_j^+ d X_i\\
&\hspace{12mm}+3.1\nu(S)\sum r_i^+\left[U_j^+\mathcal A_i(L^{>})+Y_j^+\mathcal A_i(L^{<})\right].
\end{aligned}
\tag{4}
$$

For the endpoint term the normalized coefficient of $D_0 f_y$ has magnitude $\beta c^2(z-t)/(z-w_X)$. The last transfer step from degree one in exchange (4) is a rotation in $(\Theta,-xJ/u)$, so $c|D_0|\le1/M+(u/x)T(S,1/N)$. For the single sum the bound on its scalar multiplier is $(F_Y/w_Y)(z-t)/(M r_X)<1.08$. For the double sum it is $t\sigma((z-t)/M)^2/r_X<3.1$. In the first part of the inner determinant the index $p<i$ gives $L^{>}$. In the second part interchange $p,i$ to get $L^{<}$. The factor $y$ in $S_{m-p}(y)$ pairs with $E_j$ there.

## 5. Finite arithmetic and coverage

Use [quarter.cpp](quarter.cpp) for Section 1 and [far.cpp](far.cpp) for the remaining bounds. The latter uses dyadic intervals $[b_0,b_1]$ for $S$ before clipping to the upper endpoint $\min(1024,.96825N)$. That endpoint is strictly above $S$ whenever it uses $.96825N$, by $x>.25$. Start with $[0,1]$ and successive doublings from 1, subdividing only a failing interval. The two children share the same computed midpoint. For each interval set

$$
A=\max(160,b_0),\quad U=b_1/N,\quad V=A/N,\quad
X_0=\sqrt{\max(.0625,1-U^2)},\quad Y_0=\sqrt{1-V^2}.
$$

Thus $R\ge A$, $u\le U$, $v\ge V$, $x\ge X_0$, $y\le Y_0$. Take $R=A$ and $S=b_0$ in decreasing majorants $T,\tau,\nu$, and $S=b_1$ in increasing terms. For $b_0=0$ use $T=1$, $\tau=2.5$, $\nu=1$. Both $d\le U/(N X_0)$ and $dy\le U\min(1,Y_0/X_0)/N$ hold since $y\le x$. To evaluate $dX_i$ and $dyX_i$ distribute the factor before applying the bounds. For example,

$$
dyX_i\le\max\left(dyq_b,\min\left(y K T_b+\eta dyq_b,T_b\sqrt{(yK)^2+(\eta dy/l)^2}\right)\right)
$$

using the pointwise formula before bounding any quantity. Only $X_i$ itself needs $1/d$, bounded by $\sqrt{1-(b_0/N)^2}N^2/b_0$ for $b_0>0$. At $b_0=0$ the code uses $10^{40}$ as a sentinel for $1/d$. The following details remove any dependence on that finite substitute. Here $b_1\le1$, $T_b=1$, $K\ge1/M$, and the computed $X_i$ exceeds $10^{31}$. Therefore $W_i^+$ uses the logarithmic estimate, and the minimum in (2) uses the first sum. In either ordered cost $\mathcal A_i$ with a nonempty support, the first entry contains $dX_i$ bounded above by a number at least $K\ge1/M$, times a sum containing $X_p>10^{31}$. It exceeds the alternative, since each $W_i^+<11$ and each bound on $d X_i$ is below 1. The minimum therefore uses the second entry. For empty support both entries vanish.

Assume C++20, assertions enabled, binary64 round to nearest with gradual underflow and correctly rounded basic operations and square roots, no contraction or reassociation. In `logbound` repeated doubling puts $z=2^p l$ in $[.5,1]$. Use $\log 2<.693148$ and the first twelve terms for $-\log z$ in $1-z$, with tail at most $2(1-z)^{13}/13$. The exact input here is the rational $l=i/m$. The branch at a power of two is exact for those rationals that are powers of two. Otherwise their distance from that boundary after doubling is at least $1/(2m)$.

For clarity the following estimates bound the rounding cost. All stored magnitudes stay below $10^{100}$ even before taking minima, including squares using the sentinel. Nonzero factors and partial sums used for upper estimates exceed $10^{-100}$ by $129\le m\le4095$, $1\le i,j<m$ and the subdivision floor $10^{-4}$. The single difference in $r_i^+$ uses an additive allowance $10^{-14}$ before multiplication by $I_i$. The endpoint ratios for $e_j$ include $10^{-13}$ after subtraction. These cover fewer than 25 roundings of quantities of magnitude below 10 in the ratios and below 1 in the bracket. All integer gaps are exact. Other subtractions in the majorants are $1-l$, $1-2iK$, and $1-U^2,1-V^2,1-(b_0/N)^2$. Their exact magnitudes are at least $1/4095$, $1/2$ and $.06$, respectively, so each incurs relative error below $2\cdot10^{-12}$. Here $V\le\max(160/258,.96825)$. All further arithmetic uses positive products, sums, quotients, square roots and monotone minima and maxima. Bounding the relative error by the sum of input relative errors plus $2\cdot10^{-16}$ per operation for products or quotients and the larger error plus $2\cdot10^{-16}$ for sums, minima, maxima and roots gives below $10^{-8}$ overall. For instance one may charge $10^{-10}$ on each primitive transfer or scalar bound, $10^{-9}$ on each summand of the prefix and suffix sums, $10^{-12}$ more to sum up to 4095 terms at a time, then $10^{-8}$ on the final costs. The loops require a total below $.34399$, leaving more than $.0003$ for rounding against the leading constant.

Run from this folder with the arithmetic assumptions above.

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off quarter.cpp -o quarter
./quarter
clang++ -std=c++20 -O3 -ffp-contract=off far.cpp -o far
./far
~~~

The quarter-square check is reported in [its proof](quarter.md). On arm64 macOS with Apple Clang 21.0.0 the second program checked 301,523 intervals including subdivisions. Its worst accepted cost was below $.343990$ at $m=694$. This contradicts the normalized equation (1) with the remainder in (4). Hence $R<160$. Finally $N\arcsin(160/N)$ decreases with $N$ and $258\sin(173/258)>160$ by the sine Taylor bound, proving the assertion on angles.

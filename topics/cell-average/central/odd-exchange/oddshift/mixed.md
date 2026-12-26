# The two single sums at bounded angles

Use the [tilted projections](projection.md) and the [real radial integral](../../explicit/limitgap/README.md#1-the-radial-integral). We prove

$$
\left|M_1+M_2-\frac{t I}{\Lambda(t)}\right|<.02 .
\tag{1}
$$

The grid is $h=2j\epsilon$, $l=1-h=2i\epsilon$, $1\le i,j<m$. Write $\langle g\rangle=\sum_j2\epsilon g(h)$, $q=\log(1/l)$. The centered cells fill $[\epsilon,1-\epsilon]$. We use (3) of the [even mixed bounds](../../explicit/limitgap/mixed.md#1-grid-and-coefficients) unchanged. For clarity, the averages of $1/h,1/l$ are at most $L$, that of $1/\sqrt{hl}$ at most $\pi$, and that of $1/(\sqrt h\thinspace l)$ at most $L+2$. The averages of $q,q/l,q/h$ are at most $1,L^2/2,2$ respectively. These follow by convexity on the centered cells, including $q/l$ and $q/h$ by the nonnegative power series. The same bounds apply to the integrals over the cells.

## 1. The discrete integrand

Write

$$
\kappa_j=V_j/(2\epsilon\delta)
=\frac{(1+\epsilon+2(\delta-t)\epsilon^2)(l+\epsilon/2)}
{2 C_{w_Y}(h) B^+_{w_X}(l)},\quad
\kappa(h)=l/(2JK),\qquad D_j^N=\epsilon^2 S_j(y).
$$

The denominators are those in [the coefficient estimates](coordinates.md#1-both-terminal-coefficients). By (2) there,

$$
\kappa\le 1/h,\qquad \kappa_j\le2.51/h,\qquad
|\kappa_j-\kappa|\le\epsilon\kappa(6+4/h+2/l).
\tag{2}
$$

Indeed $(1+h)(1+l)\ge2$, $(1-\epsilon/h)^{-1}\le1+2\epsilon/h$ and $1+\epsilon/(2l)\le1.25$. The two discrete functions and their limiting counterparts are

$$
\begin{array}{ll}
f_{1j}=H_{R_N}^N(h)Y_i^N, & f_1=H_R(h)Y(l),\\
f_{2j}=D_j^N Z_i^N, & f_2=D(h)Z_C(l).
\end{array}
$$

Here $D(h)=hJ_1(ah)/a$, $Y=Z_E/b$. The sums in the normalized determinant are exactly

$$
M_1=\delta\frac{B_Y^{\ast}}H\langle\kappa_j f_{1j}\rangle,\qquad
M_2=\delta\frac{B_X^{\ast}}{A_{\ast}}\frac{dE_m}{H}\langle\kappa_j f_{2j}\rangle .
\tag{3}
$$

**Lemma 1.** On the grid,

$$
\begin{aligned}
|D_j^N-D|&\le2\epsilon\min(h,\sqrt{h/a}),\\
|Z_i^N|&\le1.01 M_C(b/l+2/h),\\
|Z_i^N-Z_C|&\le M_C\epsilon(5b^2/l+8b/h+4/h^2),\\
|Y_i^N-Y|&\le\epsilon(12\sqrt b/l+12/(\sqrt b\thinspace h)),\\
|Y_i^N-Y|&\le60\sqrt b\thinspace \epsilon\qquad(h\le\min(1/b,1/2)).
\end{aligned}
\tag{4}
$$

**Proof.** Use the regular transfer estimate in [the projection comparison](projection.md#3-transfer-estimates-in-the-enlarged-angular-range) at $h$. The finite derivative is $h/a$ times the second regular component multiplied by $ay/(Nv)$, which differs from one by at most $.2\epsilon$. The discrepancy in the second component is bounded by $\epsilon\min(.68a,1.2\sqrt{a/h})$, and its magnitude is at most $\min(1,1.41/\sqrt{ah})$.

For the columns use (3) and (5) of the same proof. Put $P_{-}=B_{w_X}^-(l)$ and $P_c=C_{w_X}(l)$. We have $P_c/P_{-}\le1$, $1-P_c/P_{-}=w_X l\epsilon/P_{-}\le2l\epsilon/h$, and $0\le 1-K/P_{-}\le2\epsilon/h$. Also $|W/(bx)-1|,|bx/W-1|\le.2\epsilon$. Thus the $Z$ discrepancy divided by $M_C\epsilon$ is at most

$$
(1.1b+1.5)(b/l+2/h)+.2 b/l+2b/h+4/h^2.
$$

For $Y_i^N$ compare first with $(K/P_{-})Y$. The error divided by $\epsilon$ is bounded by

$$
5.5\sqrt b(1/l+2/(bh))+3\eta/l+.4\eta/(bh)
$$

using $P_c/K\le1+3\epsilon$. The cost of restoring $Y$ after division by $\epsilon$ is at most $2|Y|/h\le 2\eta b/l$ by the radial integral (2) and $q\le h/l$. This gives the fourth bound.

Near $h=0$ the term $1/h$ in the last computation would spoil convergence of the sum. Compare the [exact recurrence (4)](projection.md#2-matching-the-terminal-vectors) with the radial formula

$$
Y(l)=b\int_l^1 \frac{K(y')}{K(l)}H_E(y')\thinspace \frac{dy'}{y'}
$$

on $l_p-2\epsilon\le y'\le l_p$ for each $p>i$. Here $y'\ge l\ge1/2$. The ratios $B_{w_X}^-(l_p)/P_{-}$ and $K(y')/K(l)$ are at most one and differ by at most $9\epsilon/h$. Indeed $|B_{w_X}^{-}(l_p)-K(y')|\le3.01\epsilon$ also at $p=m$, while $K(l)\ge h/2$ and $1-K(l)/P_{-}\le2\epsilon/h$. The factor $(W/b)(1+1/(4p-2))y'/l_p$ differs from one by at most $6\epsilon$. The rotated discrete height $xH_{E_N^{\ast}}^N-u Q_{E_N^{\ast}}^N$ at $l_p$ differs from $H_E(y')$ by at most $(5.5\sqrt b+3.1b\eta)\epsilon$, by (5) of the projection proof, the rotation norm and $H_E'=bQ_E$. Consequently the cost divided by $\epsilon$ is at most

$$
2 b h\left(\eta(9/h+6)+5.5\sqrt b+3.1b\eta\right)
\le60\sqrt b ,
$$

using $h\le1/2$, $bh\le1$, and $\sqrt b\thinspace \eta\le1.42$. This proves Lemma 1. $\square$

## 2. Summing the errors

We give the details of the constants so the order cutoff can be checked. All costs in this section are after division by $\epsilon$. The same elementary estimates as in [Sections 3–4 of the even mixed bounds](../../explicit/limitgap/mixed.md#3-costs-of-the-transfer-errors) give

$$
|Y|\le\eta\min(b q,2.5/\sqrt l+2/(bh))\le 2.6\sqrt{h/l},
\qquad
|D|\le\min(h^2/2,h/a,1.41\sqrt h/a^{3/2}).
$$

For the $Y$ bound split at $bh=3$ using $q\le h/\sqrt l$ on the small side. For $D$ use $D'=hJ_0(ah)$ and the regular bounds. Thus $\int\kappa(|f_1|+|f_2|)\le 2.6\pi M_R+6M_C<25$ as at most one norm exceeds one.

The cost of replacing the two discrete functions by the two radial ones, with coefficient $\kappa_j$, is bounded as follows.

* The row height discrepancy times $Y$ costs at most $2.51 M_R(1.1a+1.5)2.6\pi<190000$.
* For the column $Y$ discrepancy use (4), $M_R\sqrt b\le33$ and $\langle1/(hl)\rangle\le 2L$. On $h>\min(1/b,1/2)$ the average of $h^{-2}$ with the sum restricted to this range is at most $2.01b$ by integrating from $\min(1/b,1/2)-2\epsilon$. The cost is below $2.51\cdot33(84L+25)$.
* The row derivative discrepancy times $Z_i^N$ costs at most $2.51\cdot2.02(33(L+2)+4.48L)$. Use the square-root bound for the $b/l$ term and the linear bound for $2/h$ in (4). For $D$ times the $Z$ discrepancy use the three bounds on $D$ in reverse order for the three summands of (4). This costs at most $2.51(5\cdot1.41\cdot33(L+2)+10\cdot2.24 L)$.

For the coefficient and midpoint rule use

$$
(|f_1|+|f_2|)/h\le110(1+q).
$$

Indeed $M_R b\eta\le47$, $q\le h(1+q)$, and the logarithmic column bound in transfer Corollary 2 gives $|D Z_C|/h\le M_C(1.83\sqrt b(1+q)+1)$. The coefficient error in (2) therefore costs at most $110(L^2+6L+20)$, and the two omitted ends cost at most $110(4+L)$. On the cells the midpoint error costs at most the integral of the absolute derivative. The part from $\kappa'$ costs at most $110(L^2+3L+2)$ since $|\kappa'|\le\kappa(2/l+1/h)$.

The remaining derivative costs at most

$$
8194\cdot2.6\pi+47(4L+4)
+2.21\cdot33(L+2)+6\cdot2.24L .
$$

For the first two terms use $|H_R'|\le a M_R$ and $|Y'|\le b\eta(1/l+2q/h)$ from the radial identity. For the rest use $|D'|\le\min(h,.8\sqrt{h/a})$ and $|Z_C'|\le M_C(b^2/l+2b/h+4/h^2)$ as in the even proof.

These bounds give

$$
\sum_{r=1}^2\left|\langle\kappa_j f_{rj}\rangle-\int_0^1\kappa f_r\right|
\le(300 L^2+18000 L+400000)\epsilon=:e_{\ast} .
$$

In particular the two discrete sums have combined absolute value at most $25+e_{\ast}<26$. By (3), [the normalization bounds](projection.md#1-the-exact-determinant-at-a-joint-node) and [the slope estimate](coordinates.md),

$$
\left|M_1+M_2-\frac{tI}{\Lambda(t)}\right|
\le 3e_{\ast}+78(120+45L)\epsilon+25(150+60L)\epsilon<.02 .
$$

The right side decreases for $N\ge2^{28}$. This proves (1).

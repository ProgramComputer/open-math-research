# Error in the mixed sums

Use the [radial integral](README.md) and [terminal estimates](transfer.md). We prove

$$
|I|\le25,\qquad
\left|(S_1+S_2)/\delta-I\right|
\le \epsilon(120L^2+3200L+20000).
\tag{1}
$$

The first column $Y$ in the integrand vanishes at $l=1$. We preserve this cancellation when comparing the transfers near that end. At the other end, $Q(l)/l$ grows at most logarithmically. This fact controls the error from the two shifted denominators.

## 1. Grid and coefficients

At $i=1,\ldots,m-1$ put $j=m-i$, $h=2i\epsilon$, $l=(2j+1)\epsilon=1-h$. Write $\langle g\rangle=\sum_i 2\epsilon g(h)$ and

$$
P_k(\alpha)=\epsilon^2(z-\alpha C_k),\qquad C_k=(2k+1)(k+1).
$$

Only in this file and in the secular estimate $P_k(\alpha)$ denotes a denominator. In the projection the coefficient $a_i$ divided by $2\epsilon\delta$ equals

$$
\kappa_i=\frac{(1+\epsilon+2(\delta-t)\epsilon^2)(l-\epsilon/2)}
{2P_i(\alpha')P_{j-1}(\alpha)}.
$$

For $\kappa=l/(2JK)$ we have

$$
\kappa\le 1/h,\quad
\kappa_i\le1.26\kappa,\qquad
|\kappa_i-\kappa|\le\kappa\epsilon(1/l+2.1/h+5).
\tag{2}
$$

Indeed $(1+h)(1+l)\ge2$. Direct expansion gives

$$
\begin{aligned}
P_i(\alpha')&=J+\epsilon(1-3\alpha'h)/2+(\delta-\alpha')\epsilon^2,\\
P_j(\alpha)&=K+\epsilon(1-\alpha l)/2+\delta\epsilon^2,\\
P_{j-1}(\alpha)&=K+\epsilon(1+3\alpha l)/2+(\delta-\alpha)\epsilon^2 .
\end{aligned}
$$

Thus $1-\epsilon/l\le P_i/J\le1+5\epsilon$. For the lower bound use $(1+h)/2+(1-3h)/2=l\ge3\epsilon$. For the upper bound use $1-3\alpha'h\le2J$ and $J\ge l/2$. Also $1\le P_j/K\le1+4.1\epsilon$ since $K\ge 2\epsilon(1-\epsilon)$, and $1\le P_{j-1}/K\le1+2.1\epsilon/h$ using $(1+3l)/(1+l)\le2$. The upper ratio in (2) uses $(1-\epsilon/(2l))/(1-\epsilon/l)\le1+.75\epsilon/l$. The lower uses $1/(1+x)\ge1-x$ for positive $x$.

We will use

$$
\begin{aligned}
&\langle1/h\rangle,\langle1/l\rangle\le L,\qquad
\langle1/\sqrt{hl}\rangle\le\pi,\qquad
\langle1/(\sqrt h\thinspace l)\rangle\le L+2,\\
&\langle q\rangle\le1,\quad
\langle q/l\rangle\le L^2/2,\quad \langle q/h\rangle\le2,\qquad q=\log(1/l).
\end{aligned}
\tag{3}
$$

The centered grid cells of width $2\epsilon$ fill $[\epsilon,1-2\epsilon]$. Convexity gives the first two bounds and the third follows from $1/\sqrt h\le1+l/\sqrt h$. For the second line use right intervals $[h,h+2\epsilon]$ since the three functions increase. Their integrals are bounded by integrating up to $1-\epsilon$ for the middle one, and up to one otherwise. For the last integral integrate the logarithm series to get $\sum_{k\ge1}1/k^2\le2$. The same bounds hold for the continuous integrals over the centered cells.

## 2. The finite integrand

Write $H_{V,k}^N,Q_{V,k}^N$ for the two components of $T_c^N(k\epsilon)V_N$ with the angle determined by the vector as in the radial integral. Put $W=N\sin(b\epsilon)$, $w=W/N$, $z_b=\cos(b\epsilon)$. For a column vector $V$ define

$$
Z_V^N=\frac{W}{l}\left(w H_{V,2j+1}^N+z_b Q_{V,2j+1}^N\right)
+\frac{\alpha H_{V,2j+1}^N}{P_j(\alpha)},\quad
Y^N=Z_E^N/b.
$$

The [projected column identity](../projection.md#3-transfer-of-the-mixed-terms) shows that these are $N^2\mathcal C(W_j)$ for $V=C$, and $\mathcal B(W_j)$ for $Y^N$. Define $D^N=b_1\epsilon^2 D_{2i}$ on the row and $A^N=H_{R,2i+1}^N$. The two mixed sums divided by $\delta$ add up to $\langle\kappa_i f_i\rangle$ with

$$
f_i=A^N Y^N+D^N Z_C^N .
$$

By [transfer Lemmas 1 and 3](transfer.md),

$$
\begin{aligned}
|A^N-H_R(h)|&\le M_A(2.07a+1.2)\epsilon,\qquad |A^N|\le1.001 M_A,\\
|D^N-D(h)|&\le3\epsilon\min(h,\sqrt{h/a}),\\
|Z_C^N|&\le1.01 M_C(b/l+2/h),\\
|Z_C^N-Z_C|&\le M_C\epsilon(4b^2/l+15b/h),\\
|Y^N-Y|&\le\epsilon(7.2\sqrt b/l+20/(\sqrt b\thinspace h)).
\end{aligned}
\tag{4}
$$

The row height uses $h+\epsilon$ so the shift costs at most $aM_A\epsilon$. For the row derivative put $x=h+\epsilon\le1.5h$. Then $D^N=b_1 x V_{2i+1,2}/(N\sin(a\epsilon))$ with $V$ from transfer Lemma 1. We have $|b_1 a/(N\sin(a\epsilon))-1|\le.044\epsilon$ by (7) there. Therefore $|D^N-D(x)|$ is at most

$$
\epsilon\min(.68x,1.2\sqrt{x/a})+
.044\epsilon\min(x/a,1.41\sqrt{x/a}/a).
$$

Use $D'(x)=x p_a(x)$ and $|p_a(x)|\le\min(1,1.41/\sqrt{ax})$. To keep the stated factor 3 we use the stronger $|p_a(x)|\le.8/\sqrt{ax}$ from [transfer (5)](../transfer.md#2-the-usual-solutions), by taking odd degrees tending to the desired scaled angle as in transfer Corollary 2.

For the last two bounds in (4), the first term of $Z_V^N$ has error at most $b/l$ times the state error plus $b/l$ times $(b+.043)\epsilon |V_N|$ from rotation and the sine ratio. In the second term the error is at most $2/h$ times the state error plus $2/h$ times $4.1\epsilon |V_N|$. Use (6) of the transfer estimates and divide by $b$ for $Y^N$.

**The short end.** When $h\le\min(1/b,1/2)$ we improve the last bound to

$$
|Y^N-Y|\le50\sqrt b\thinspace \epsilon .
\tag{5}
$$

In fact, by the [column recurrence](../mixed.md#1-coefficients-and-initial-estimates), with $P_k=P_k(\alpha)$,

$$
Y^N=\frac{P_m}{P_j}\mathcal B(W_m)
+\frac{W^2}{b}\sum_{k=j+1}^m
\frac{P_{k-1}}{P_j}\frac{2\epsilon}{x_k}
\left(1-\frac1{4k}\right) H_{E,2k-1}^N,\qquad x_k=(2k-1)\epsilon .
$$

The endpoint costs at most $2b\eta\epsilon$. Indeed in the first order use the [exact endpoint](../projection.md#3-transfer-of-the-mixed-terms) $-\beta v^2(t+d/N)$ with $v(t+d/N)\le L_N/r$. In the second order the formula there bounds it by $2.27\eta u^2$. Compare each term with the integral (2) of the radial argument on $[x_k,x_k+2\epsilon]$. For $y$ there, $x_k\ge l\ge1/2$ and

$$
\left|\frac{P_{k-1}}{P_j}-\frac{K(y)}{K(l)}\right|
\le 4.1\epsilon+\frac{2\epsilon}{K(l)}
\le 7\epsilon/h .
$$

Here $P_{k-1}/K(x_k)$ and $P_j/K(l)$ are between one and $1+4.1\epsilon$. Also $|(W/b)^2(1-1/(4k))y/x_k-1|\le6\epsilon$. The height differs from $H_E(y)$ by at most $(5.5\sqrt b+2b\eta)\epsilon$, using (6) of the transfer estimates and $H_E'=bQ_E$. Thus a bound for the total discrepancy is

$$
2b\eta\epsilon+2bh\epsilon\left(\eta(7/h+6)+5.5\sqrt b+2b\eta\right).
$$

Here the ratios of denominators are at most one and $\int_l^1dy/y\le2h$. Since $h\le1/2$, $bh\le1$, and $\sqrt b\thinspace \eta\le1.42$, this proves (5).

## 3. Costs of the transfer errors

The continuous column satisfies

$$
|Y|\le\eta\min(b q,\thinspace 2.5/\sqrt l+2/(bh))\le 2.6\sqrt{h/l}.
\tag{6}
$$

Use (2) of the radial argument for the first alternative and (4) of the transfer argument for the second. For $bh\le3$ use $q\le h/\sqrt l$ and $\eta\sqrt b\le1.42$, giving factor $1.42\sqrt3$. For $bh>3$ use $(2.5+2/3)1.42/\sqrt3<2.6$.

We quote costs after division by $\epsilon$. All use (2), (3), (4), $M_A a,M_A b\le514$, $M_A\sqrt b,M_C\sqrt b\le23$.

* For $(A^N-H_R)Y$ the cost is at most $1.26 M_A(2.07a+1.2)2.6\pi<11100$.
* For $A^N(Y^N-Y)$ the cost is at most $1900L+1200$. In the short range use (5), giving $1.26\cdot1.001\cdot50\cdot23 L$. Elsewhere use (4) and $\langle1/(hl)\rangle\le2L$. On this complementary range $\langle h^{-2}\rangle\le2.01b$ by integrating from $\min(1/b,1/2)-2\epsilon$. This gives the further cost $1.26\cdot1.001\cdot23(14.4 L+40.2)$.
* For $(D^N-D)Z_C^N$ the cost is at most $1.26\cdot3\cdot1.01(23(L+2)+4.48L)$. Use $\sqrt{h/a}$ for the first column term and $h$ for the second. For $D(Z_C^N-Z_C)$ use $|D|\le\min(h/a,1.41\sqrt h/a^{3/2})$ to obtain $1.26(4\cdot1.41\cdot23(L+2)+15\cdot2.24 L)$. Together these two bounds are below $320L+515$.

## 4. Coefficients and quadrature

First observe that $|I|\le 2.6\pi M_A+6M_C<25$, since at most one of $M_A,M_C$ exceeds one. Indeed use (6), $|Z_C|\le M_C(2.5b/\sqrt l+2/h)$ and $|D|\le\min(h/a,h^2/2)$ from the derivative of $D$. We will also use

$$
|f|/h\le80(1+q).
\tag{7}
$$

The first term uses $q\le h(1+q)$ and $M_A b\eta\le33$. For the second use the logarithmic estimate (4) of the transfer proof, giving $|D Z_C|/h\le M_C(1.83\sqrt b(1+q)+1)$. This proves (7).

Continue dividing costs by $\epsilon$. The coefficient error $\langle|\kappa_i-\kappa|\thinspace |f|\rangle$ costs at most

$$
80(.5L^2+3.1L+15)
$$

by (2), (3) and (7). The two omitted ends $[0,\epsilon]$ and $[1-2\epsilon,1]$ together cost at most $80(6+2L)$ by (7). On each centered cell the integral differs from the midpoint rule by at most $\epsilon$ times the integral of the absolute derivative there, by integrating from the midpoint in both directions. Since $|\kappa'|\le\kappa(2/l+1/h)$, the term involving $\kappa'f$ costs at most $80(L^2+3L+2)$.

For the remaining derivative integrate $|f'|/h$ on the cells. The term from $H_R'$ costs at most $514\cdot2.6\pi$. For $Y'$ differentiate the radial formula (2), obtaining $|Y'|\le b\eta(1/l+2q/h)$. Thus its term costs at most $33(4L+4)$ by $q\le h(1+q)$. For $D'$ use $|D'|\le\min(h,.8\sqrt{h/a})$ and $|Z_C|\le M_C(b/l+2/h)$. For $Z_C'$ use

$$
|Z_C'|\le M_C(b^2/l+2b/h+4/h^2).
$$

This follows from $(Q/l)'=-b H/l$ and $K\ge h/2$. Use $|D|\le\min(1.41\sqrt h/a^{3/2},h/a,h^2/2)$ in the three terms. Together the two ordinary-derivative terms cost at most $2.21\cdot23(L+2)+6\cdot2.24L$. The total for $|f'|/h$ is therefore below $205L+4500$.

Adding all the costs in Sections 3 and 4 gives (1).

# Lower bounds for the leading terms of the even determinant

Research argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). Use the notation and effective bend of the [projected determinant](projection.md). No Lean or Rocq verification.

**Proposition.** Suppose $1/4\le t\le1$, $0<s,r<1$, and $R\ge2^{24}$ in the [order convention](projection.md#2-choosing-the-order). At every common node $Q(s,r)=G(s,r)=0$, the term $B_0$ of Lemma 2 there satisfies

$$
B_0>
\begin{cases}
0.23 & r\le1/2,\\
0.90 & r>1/2 .
\end{cases}
$$

When $r\le1/2$ we have $R=Nv$ with no restriction on $Nu$. The estimate concerns the terms outside the mixed sum. It does not require a zero weight.

The only dangerous regime is close to the axis, where $L$ can be of order $1/N$. The effective bend keeps the second solution in the correction under control even there. The two node equations then give a lower bound on the phase $Nr$ whenever the two leading terms could nearly cancel.

## 1. Estimates for the second order

First, $N\ge2^{24}$ and $\delta<5.6$. For the latter, repeat [Lemma 2 of the horizontal proof](../effective-even/horizontal.md#1-coefficients) at $z=C_m+5.6$ and $t=1$. The interior summands only used $C_m<z\le C_m+6$ in that estimate. Each end contributes at most $1/5.6$ by the [secular equation](../even-axis/horizontal.md#1-the-two-competing-oscillations), so the sum is at most

$$
\frac2{5.6}+\frac13+\frac49\log 2+
\left(\frac34+\frac1{4m}\right)\frac{1+\log m}{m}<1
$$

for $m\ge2^{23}$, using $\log2<0.694$. Monotonicity gives the claim. In particular

$$
0<\rho\le1,\qquad \rho d<5.600001,\qquad a,b<2/N^2.
$$

For now suppose $r\le1/2$. Write $x=tNr/(dv)$, so $tr^2/L^2=x^2/(t(1+x^2))$. We claim that

$$
B_0\ge 0.99999+
\rho\left(0.99999\frac{x^2}{1+x^2}
-1.000001\frac{\sqrt u}{v^{3/2}\sqrt{1+x^2}}\right).
\tag{1}
$$

Here we use the expression for $B_0$ in the second order even away from a node.

To bound the term with $\beta$, the choice of $e$ gives the exact simplification

$$
A=(1-a)e\zeta K E_1/\delta
=(1+a)\left(-1+\frac{5(1-3b)r^2}{2(1-6b)}\right).
$$

Hence $-2\le A\le0$ for $r\le1/2$. With $q=\mathrm{arctanh}(s)+As$, we have $|q|\le\mathrm{arctanh}(s)\le s/u$, since $s\le\mathrm{arctanh}(s)$ and the last upper bound follows by differentiation. The shifted solution gives

$$
u^2 Z_N(s)-asp-Aspu^2=u^2(Z_N^{\mathrm{real}}(s)-qp)-asp.
$$

By [the transfer estimates (4) and (5)](transfer.md#2-the-usual-solutions) and Cauchy–Schwarz,

$$
\begin{aligned}
u^2|Z_N^{\mathrm{real}}(s)-qp|
&\le\sqrt{\frac\pi{2N}}\sqrt{u^3(1+4q^2/\pi^2)}
\le\sqrt{\frac\pi{2N}}\sqrt u,\\
|\beta|&\le\frac1L\sqrt{\frac2{\pi Nv}\frac{2Nv+v+1}{2Nv+v-1}} .
\end{aligned}
$$

The last square root in the first line uses $u^2+s^2=1$. Since $d/L=N/(v\sqrt{1+x^2})$, this proves the negative term in (1), with an additional loss at most $3N^{-3/2}$ for $asp$ by $|p|\le1$ and $v\ge\sqrt3/2$.

For the other terms, $1-c_0=\delta/\zeta<3/N$, $e\zeta K<9$, $e<2/N$, and $0<\lambda\le1$. Lemma 3 of the projected determinant gives $|X-1|<30/N$ and

$$
c_0(X f_0(s)-F X_0)=sp e(1-hv^2)\zeta K u^2.
\tag{2}
$$

Indeed $f_0=\delta W_m(1)$ and $c_0\delta(1/(2n+1)+1/\delta)=1$. Since $|1-hv^2|\le1.5$, the right side of (2) has magnitude at most $13.5u^2 |p|\le11/\sqrt N$ by transfer (5).

For $J(1)$ use [transfer (3)](transfer.md#1-propagation) with the solution $r(\beta Z_l-\gamma P_l)$ at $r$. Its terminal norm is $r/L\le4$ by the Wronskian, and $J(1)$ is the first entry at $l=1$. Hence $|J(1)|\le4\sqrt{3(1+2/v)/N}\le12/\sqrt R$. Consequently

$$
c_0 X_0+c_0(X f_0(s)-F X_0)J(1)\ge1-135/R.
\tag{3}
$$

This absorbs the additional loss above and proves (1). Both (2) and (3) hold also for $r>1/2$ in the second order.

## 2. A lower bound on the phase at common nodes

**Lemma.** When $d\le8$ and $u\ge1/2$, every common node in the proposition satisfies

$$
Nr>0.425\min(d,5.6).
\tag{4}
$$

**Proof.** Suppose the opposite and write $y=Nr\le2.38$. Then $v>0.99999$ and $t\ge 1-8/C_m>0.99999$. By the second expansion of $Q$ and $F=g(r)/r$,

$$
(t+\lambda\rho)D_n(r)+d\frac{P_N(r)}r
=F-\lambda c_0 f_0(s)-\lambda\sum_{i=1}^{m-1}a_i D_{2i}(r) W_j(1)(s),
\qquad j=m-i .
\tag{5}
$$

Thus the first-variable top derivative has canceled up to the factor $1-c_0$. The right side is small on the scale of $\xi_m=P_N'(0)$.

Indeed $|F-\lambda c_0 f_0(s)|<8$. Use $F=\lambda f_0(s)+e(1-hv^2)\zeta(P_{n-2}(s)-P_n(s))$, $e\zeta<9/4$, $|P_l|\le1$, and $|D_n(s)|\le1.4\sqrt N/u^{3/2}$ by transfer (4). For $1\le i<m$ the same transfer estimate gives

$$
|D_{2i}(r)|\le2.5\sqrt i,\qquad
|W_j(1)(s)|\le\frac{1.4}{\sqrt{2ju}}(1+1/u)\le\frac{4.2}{\sqrt j}.
$$

Here $z-C_j\ge iN\ge 2j+1$. Also $a_i\le1.26\delta/(i+1)$ since

$$
T_i(t)T_{j-1}(1)\ge j(i+1)(N+2i+2)(N+2j)\ge 2N^2 j(i+1),
$$

and $4j+1\le5j$. Integrating the convex function $1/\sqrt{x(m-x)}$ over unit intervals centered at $1,\ldots,m-1$ gives $\sum_{i=1}^{m-1}1/\sqrt{ij}\le\pi$. Thus the sum in (5) has magnitude at most $1.26\cdot 5.6\cdot 2.5\cdot4.2\pi<233$. Since $|\xi_m|\ge\sqrt{2N/\pi}>3200$ by [Wallis's bounds](../effective-even/horizontal.md#1-coefficients), the right side divided by $\xi_m$ has magnitude below $0.08$.

For $0\le w\le r$, [Lemma 4 of the horizontal proof](../effective-even/horizontal.md#2-the-complex-equation) gives

$$
\left|D_n(w)/\xi_m-\cos(Nw)\right|<10^{-6}.
$$

In fact, for $\phi=\arcsin w$ the change of phase $(N+1/2)\phi-Nw$ lies between $0$ and $Nw^3+\phi/2<10^{-7}$. Both $(1-w^2)^{-3/4}-1$ and $\exp(3\tan\phi/(4N))-1$ are below $10^{-12}$. Integrating from zero to $r$ controls $P_N(r)/(r\xi_m)$ by $\sin y/y$ with the same error. Consequently (5) implies

$$
\left|(t+\lambda\rho)\cos y+d\frac{\sin y}{y}\right|<0.081.
$$

For $y\le\pi/2$ the expression is at least $2d/\pi\ge2t/\pi$ by $d\ge\delta\ge t$. For $\pi/2\le y\le2.38$ it is at least

$$
2\cos(2.38)+\sin(2.38)/0.425>0.17,
$$

since $d/y\ge1/0.425$. For example the cosine and sine series through degrees 10 and 11 give lower bounds $-0.724$ and $0.690$ respectively. Both ranges contradict (5). $\square$

## 3. The horizontal band

If $r\ge0.01$, the loss in (1) is below $0.001$ by $\rho d<5.600001$, $L\ge tr\ge1/400$, and $v\ge\sqrt3/2$. Otherwise $1.000001v^{-3/2}<1.0001$. For $u\le1/2$ or $d\ge8$ the loss is then below $0.71$, which suffices.

In the remaining case let $b_\ast=\min(1,5.6/d)$. Then (4) and $t>0.99999$ give $x\ge0.424 b_\ast$, while $\rho\le1.000001 b_\ast$. The decreasing function

$$
H_\ast(x)=\frac{1.0001}{\sqrt{1+x^2}}-\frac{0.99999x^2}{1+x^2}
$$

is positive up to $0.424$. Hence (1) gives

$$
B_0\ge 0.99999-1.000001 b_\ast H_\ast(0.424 b_\ast).
$$

For $0\le y\le1$ the function $y H_\ast(0.424y)$ is increasing. With $x=0.424y$, the derivative of the positive term is $1.0001/(1+x^2)^{3/2}>0.77$, and the derivative of the subtracted term is at most $3x^2<0.54$. Since $H_\ast(0.424)<0.769$, this proves the bound for $r\le1/2$. $\square$

## 4. Above the horizontal band

Suppose $r>1/2$. Here $L\ge tr\ge1/8$ and $|\beta|\le1/L\le8$ by $|V_N|\le1$ in transfer Lemma 3. The formula for $A$ gives $|A|\le2$, so now $|q|\le3s/u$. By the same Cauchy–Schwarz argument as in Section 1,

$$
|u^2 Z_N(s)-asp-Aspu^2|
\le \sqrt{\frac{\pi}{2N}}\sqrt{u^3+(36/\pi^2)us^2}+a
\le\frac{2.5}{\sqrt N}.
$$

Since $X>0$ and $\rho d<5.600001$, this gives $B_\ast>-0.028$. In the second order, (3) now gives the claim.

In the first order $R=Nu$. The transfer estimates give $|p|\le0.8/\sqrt R$, $|J(D_{2i})|\le 4$ by contraction for $0\le i\le m$, and $|H(1)|\le\sqrt{3(1+2/u)/N}\le3/\sqrt R$ by the terminal norm one of $H$. Thus $|sp M_f J(1)|<0.017$ by $|M_f|<21$.

For the remaining term, put $T=T_{m-1}(t)=d+(2N-1)t$. Apply the last terminal state in [the projected determinant](projection.md#3-transfer-of-the-mixed-terms) to $P_n(r)=rP_N(r)+v^2 D_n(r)/N$ and use $D_{n-2}=D_n-(2N-1)P_n$. At a common node this gives

$$
D_{n-2}(r)-FJ(D_{n-2})
=-\beta\left[d+(2N-1)(tr^2-dv^2/N)\right].
$$

The bracket has magnitude at most $T$ since $|1-(2N-1)v^2/N|\le1$. Therefore

$$
\frac{\rho d}T|\mathcal T(1\otimes D_{n-2})|
\le5.600001\left(\frac{24}{\sqrt R}+\frac{4.004}{T}\right)<0.034,
$$

using $T\ge (2N-1)/4$ and $|X|\le1.001$. The first order has $B_0>1-0.028-0.017-0.034>0.90$ as required. $\square$

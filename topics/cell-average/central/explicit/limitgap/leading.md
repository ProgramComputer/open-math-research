# The leading terms and the secular root

Use [the radial notation](README.md) and [the terminal vector bounds](transfer.md#2-the-terminal-vectors). In particular $\epsilon=1/N$ and $L=\log N$. The length $L_N$ belongs to the finite vertical projection.

## 1. Extracting the factor that persists at equal weights

**Lemma 1.** In both orders $|B_0-1-\rho|\le5000\delta\epsilon$ for the extended tests, without either node equation.

**Proof.** Write $\chi=\rho d/\delta$, $h_y=tr^2/L_N^2$. We have $1\le \chi\le1+2\epsilon^2$, $1/L_N<2.24$, $|\beta|\le1/L_N$, and

$$
h_y-1=\frac{t(1-t)r^2-(dv/N)^2}{L_N^2}.
$$

Since $(1-t)/d\le2\epsilon^2$ and $dv^2/N^2\le.501v^2<.127\epsilon$, (7) of the transfer estimates yields $|\rho(Xh_y-1)|/\delta<\epsilon$. This is the step where keeping $\rho$ intact matters. At $t=1$ it is one for every order.

For the degree-one derivative entries $H(1),J(1)$ of the projection we have

$$
|H(1)-sp|\le u,\qquad |J(1)-\beta|\le v/L_N .
$$

Indeed at index zero the corresponding first components are $p$ and $r\beta$ by the regular rows in transfer Lemma 1. For the first inequality subtract $s(s H(1)-u Q_1)$ from $H(1)$ and use contraction. For the second, $r\beta=rJ(1)-v Q_1$ and the vertical terminal norm is $r/L_N$.

In [the formula](../projection.md#2-choosing-the-order) for $B_\ast$, $u^2 Z_N(s)=sp-H(1)$. Therefore

$$
\frac{|B_\ast-\rho|}{\delta}\le
\epsilon+\chi|\beta|(u+2\epsilon^2+1.501u^2)<1160\epsilon .
$$

Here $|E_1|\le1$ and $e\zeta K_{\mathrm{bend}}/\delta\le1.501$. In the second order $|c_0 X_0-1|\le\delta\epsilon$ since $c_0=(2N-1)/(2N-1+\delta)$. The [identity for the bracket](../heads.md#1-estimates-for-the-second-order) gives $c_0(X f_0(s)-F X_0)=sp e(1-h_{\mathrm{bend}}v^2)\zeta K_{\mathrm{bend}}u^2$, of magnitude at most $1.501\delta u^2$. Thus the claim follows in this order.

In the first order put $T=d+(2N-1)t\ge2N-1$ and $D_\ast=(2N-1)v^2(t+d/N)/T\le2v^2$. The [last-column formula](../heads.md#4-above-the-horizontal-band) holds with $g(r)/r$ in place of $F$, where $g(r)$ here denotes the vertical polynomial of the projection. This is exactly the convention in [the extension](../compact/analytic.md#1-which-quantity-to-continue). It gives

$$
\frac{B_0-B_\ast-1}{\delta}
=\beta \chi H(1)(1-D_\ast)-sp\frac{M_f}{\delta}J(1)-\frac{\chi X}T J(D_{n-2}).
$$

Use $|M_f/\delta-1|\le.4\epsilon$, $|H(1)|\le1$, $|J(1)|,|J(D_{n-2})|\le r/L_N$. After adding and subtracting $\beta sp$ the absolute value is bounded by

$$
2.24(u+2\epsilon^2+2\chi v^2+v+.4\epsilon)+1.2\epsilon<2400\epsilon .
$$

This proves Lemma 1. $\square$

## 2. A uniform secular comparison

**Lemma 2.** Suppose $\delta$ solves the [secular equation](../../even-axis/horizontal.md#1-the-two-competing-oscillations). Then

$$
\frac{\delta}{1+\rho}\le2.81,\qquad
\left|\frac{\delta}{1+\rho}-\frac{t}{\Lambda(t)}\right|
\le(170+40L)\epsilon .
$$

**Proof.** Let $I_N'$ denote the interior of that sum, with the prime just a label. After multiplication by $\delta$ the two endpoints give

$$
\delta(1-I_N')=
t\left(\frac{z}{z-t}\frac{2N-1}{2N-1+\delta}
+\rho\frac{C_m}{z-t}\right).
$$

Divide by $1+\rho$. The right side differs from $t$ by at most $4\epsilon$ since each fraction or product multiplying $1,\rho$ differs from one by at most that much.

Use the grid and denominators of [the mixed estimates](mixed.md#1-grid-and-coefficients), now with $\alpha'=1,\alpha=t$. The interior summands are $2\epsilon$ times

$$
\frac{t(1+\epsilon+2\delta\epsilon^2)(h+\epsilon/2)l(l+\epsilon)}
{4P_i(1)P_{i-1}(1)P_j(t)}.
$$

The expression with shifts removed is

$$
\sigma(h)=\frac{t h l^2}{4J^2 K}
=\frac{2t}{(1+h)^2(1+l)}\frac{1-l^2}{1-tl^2},
$$

whose integral is $1-\Lambda(t)$. The ratio of finite to continuous expressions differs from one by at most $\epsilon(13+4/l+1/h)$. Indeed $P_{i-1}(1)=J+\epsilon(1+h)/2+\delta\epsilon^2$ so $1\le P_{i-1}(1)/J\le 1+\epsilon/l+ 2.1\epsilon$ since $J\ge3\epsilon(1-1.5\epsilon)$. Use the other denominator bounds in the mixed estimates. For the upper bound combine $(1+\epsilon/l)/(1-\epsilon/l)\le1+3\epsilon/l$ with $1+\epsilon/(2h)\le1.25$. For the lower bound discard the three numerator increases.

Both factors of $\sigma$ are monotone and between zero and one. Thus $\sigma\le1$ and its total variation is at most two. The midpoint error is at most $4\epsilon$ by bounding the oscillation on each interval by its variation. The omitted ends cost $3\epsilon$. By (3) of the mixed estimates we get

$$
|1-I_N'-\Lambda(t)|\le(20+5L)\epsilon .
$$

Finally $\Lambda(t)\ge\Lambda(1)=2/3-(4/9)\log2>.358$ by integrating the decreasing rational factor at $t=1$. Therefore $1-I_N'>.357$. This gives the first assertion and an error bound of

$$
\epsilon\left(\frac4{.357}+\frac{20+5L}{.357^2}\right)<(170+40L)\epsilon .
$$

This proves Lemma 2. $\square$

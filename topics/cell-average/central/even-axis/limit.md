# The even case has the same radial obstruction

Partial result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq verification.

**Theorem.** For all sufficiently large even $n$ and all $-1\le\theta\le1$, a single square attains the optimum of [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) on ordinary total degrees $2n,2n+1$.

We use $e=t/(2n)$ in the modified polynomial, so the initial point of the [continuation argument](../path.md) is unchanged. The [modified rule](../bend/bend.md) preserves the annihilation and boundary conditions and has coefficients analytic in $t$ wherever the original construction does. Thus the same argument applies. The [horizontal](horizontal.md) and [vertical](vertical.md) arguments exclude both axes for all large even $n$. If the conclusion failed at arbitrarily large even $n$, we would obtain a sequence of simultaneous zeros $q=B_e=W_e=0$ with $0<s,r<1$ after reflection.

By [localization](localize.md), along a subsequence both radii tend to finite limits

$$
mu\to x,\qquad mv\to y,\qquad t\to T,\qquad
\rho\to R,\qquad\delta\to\delta_0 .
$$

Use $N=2m^2$ and retain the [determinant notation](matrix.md), in particular $a=1/z$, $b=t/z$ in the finite calculation. For radial functions use $\mathcal D$ for the complex wave called $D$ in the [radial reduction](../aniso-odd/odd.md#3-the-common-radial-correction), and use $F_h(x)=J_1(2xh)h/x$, with $F_h(0)=h^2$. This distinguishes the radial functions from the Legendre derivatives and from $f$ in the finite calculation. Set $p_h(x)=J_0(2xh)$, $F=F_1$ and

$$
\begin{aligned}
G_T(y)&=T F(y)+(1-T)p_1(y),\\
H_T(y)&=T\mathcal D(y)+(1-T)y\mathcal D'(y)/2,\\
U_x(h)&=\mathcal D(xh)+1-h^2,\qquad
U_y(l)=\mathcal D(yl)+1-Tl^2.
\end{aligned}
$$

Use $U_x,U_y$ as separate profiles even when the two arguments agree. For profiles $S,L$ use

$$
I_T(S,L)=\int_0^1 \frac{S(h)}{1-h^2}
\left(\frac{L(l)}{1-Tl^2}\right)'_{l=1-h}\thinspace dh,\qquad
\Lambda(T)=1-T I_T(F_{\bullet}(0),F_{\bullet}(0)).
$$

In this notation $I_T(F_{\bullet}(0),F_{\bullet}(0))$ has the expression $\int_0^1 2h/((1+h)^2(1-T(1-h)^2))\thinspace dh$ by integration by parts. Its value at one is $1/3+(4/9)\log 2$.

## 1. The same mixed limit up to equal weights

**Lemma 1.** We have

$$
\frac{\delta_0}{1+R}=\frac{T}{\Lambda(T)},\qquad
F(x)=G_T(y)=c,\qquad
(1+R)c+\delta_0 I_T(F_{\bullet}(x),F_{\bullet}(y))=0.
\tag{1}
$$

In particular $x,y>0$.

**Proof.** For the first identity multiply the [scalar equation](horizontal.md#1-the-two-competing-oscillations) by $\delta$ before passing to the limit. The two endpoints at $j=m,0$ tend to $T$ and $TR$ respectively. The same dominated sum as in Lemma 2 there gives $\delta_0(1-\Lambda(T))$ for the interior. Also $R>0$ implies $T=1$. The [Legendre scaling](../axis/interior/limit/limit.md#1-scaling) now gives $f(s)/N\to F(x)$ and $g(r)/N\to G_T(y)$. These agree by $g(r)=rf(s)$.

For the last identity decompose

$$
Q=D_n\otimes1+\rho\thinspace 1\otimes D_n+Q_{\mathrm{mix}} .
$$

In [the first expansion (3)](localize.md#2-two-expansions-of-the-kernel) keep the terms $1\le i\le m-1$, $j=m-i$. The $i=0$ row after removing $\rho\thinspace 1\otimes D_n$ is precisely

$$
-\frac{\delta(z-t)}{(z-1)(z-t C_{m-1})}\thinspace 1\otimes D_{n-2}.
\tag{2}
$$

Its coefficient is $O(1/n)$. In the interior the row acts in the second variable on Legendre data $V_l$, $0\le l\le j$, as

$$
p_i\left(V_j+\frac{t\sum_{l=0}^j(4l+1)V_l}{z-t C_j}\right)
\tag{3}
$$

with $p_i$ from the localization argument. For $h=i/m$ in compact subsets of $(0,1)$ the rescaled action $m$ times (3) on data with limiting profile $V$ tends to

$$
\frac{\delta_0}{1-h^2}
\left(\frac{\int_0^l 2w V(w)\thinspace dw}{1-Tl^2}\right)'_{l=1-h}.
$$

Indeed $m p_i$ tends to $2\delta_0 l/((1-h^2)(1-Tl^2))$. The row on unit data is bounded by $K m/i^2$ using $p_i\lesssim1/i$ and $z-t C_j\gtrsim ni$. Since $|D_{2i}(s)|/N\lesssim(i/m)^2$, each summand after division by $N$ costs $O(1/m)$. Substituting $V_l=P_{2l}(r)$ and passing to the integral now gives $Q_{\mathrm{mix}}(s,r)/N\to\delta_0 I_T(F_{\bullet}(x),F_{\bullet}(y))$. The two pure terms have combined limit $(1+R)c$ since $R=0$ unless $T=1$. This proves (1).

For positive argument $F$ and $G_T$ are strictly below one by the integral representation of $J_0$ as an average of cosines, and $F(x)=\int_0^1 2h p_h(x)\thinspace dh$. Thus if one radius is zero the other is zero too. This contradicts (1) since the integral at two zero arguments is positive.

## 2. The determinant limit

Use the shifts of both second solutions from [the anisotropic calculation](../aniso-odd/odd.md#3-the-common-radial-correction), so at degree $2i$ or $2i+1$ with $i/m\to h>0$, $-u^2 Z_{2i}'(s)\to\mathcal D(xh)$ and $Z_{2i}(s)\to-\mathcal D'(xh)/(4xh)$. Apply the analogous limits at $r$. Then $X'\to\mathcal D(x)$ and $Y'\to H_T(y)$ by the exact identities of the determinant formula.

**Lemma 2.** With the mixed polynomial of Section 1,

$$
\begin{aligned}
U Q_{\mathrm{mix}}&\to\delta_0 I_T(U_x,F_{\bullet}(y)),\\
V Q_{\mathrm{mix}}&\to\delta_0 I_T(F_{\bullet}(x),U_y),\\
N UV Q_{\mathrm{mix}}&\to\delta_0 I_T(U_x,U_y).
\end{aligned}
$$

An unintegrated variable is evaluated at the coordinate of the common zero.

**Proof.** In the first variable replace $D_{2i}/N$ by $U(D_{2i})$, whose limit is $U_x(h)$ by the determinant identities. In the second variable the replacement is $P_{2l}\mapsto N V(P_{2l})$. Its limiting profile at $p=l/m>0$ is $y\mathcal D'(yp)/(2p)-T$. Integration with weight $2p$ from zero to $l/m$ thus gives $U_y(l/m)$ by $\mathcal D(0)=-1$.

For domination, the first variable costs $O((i/m)^{3/2})$ by [the localization estimates](localize.md#1-wave-estimates), also after the fixed shifts. The second variable costs $O(\sqrt{m/(l+1)})$ including at zero since $N V(1)=O(1+\log m)$. For (3) the weighted average of this majorant over $0\le l\le j$ costs at most $K\sqrt{m/(j+1)}$ by summing $\sqrt{l+1}$. Thus the product with row mass is at most $K/\sqrt{i(m-i)}$. Its tails are uniformly summable, and the same majorant in the inner weighted sum justifies its Riemann limit. The extra term (2) costs $O((1+\log m)/n)$ even after the two replacements. This proves the lemma.

**Completion of the proof.** The pure terms must be combined before taking limits, because the shifted divided differences of a constant contain a logarithm. The contribution of $D_n\otimes1$ to $\mathcal L(M)$ of [the determinant formula](matrix.md) is

$$
Y' U(D_n)+r V(1)[f,D_n],
$$

using the bracket defined there. The bracket is bounded by the explicit formulas since $e\zeta=O(1)$, so the second term vanishes. The first tends to $H_T(y)\mathcal D(x)$. The contribution of $\rho\thinspace 1\otimes D_n$ is

$$
\rho d U(1)(1-rg(r)/z)+\rho r X' V(D_n)
$$

by [identity (6)](localize.md#3-excluding-unbounded-radii). The first vanishes since $\rho d$ is bounded. The second tends to $R\mathcal D(x)H_T(y)$, since $R>0$ forces $T=1$. Finally the remainder $E$ tends to $\delta_0(c-1)$ since $v\to0$ and $\bar f(s)/z\to c$.

With Lemma 2 and $g(r)/N\to c$, division by $1+R$ now gives

$$
\begin{aligned}
0={}&\mathcal D(x)H_T(y)+\frac{T}{\Lambda(T)}
\bigl[H_T(y) I_T(U_x,F_{\bullet}(y))\\
&+\mathcal D(x) I_T(F_{\bullet}(x),U_y)
-c I_T(U_x,U_y)+c-1\bigr].
\end{aligned}
$$

Together with (1) these are exactly the [radial equations](../aniso-odd/radial.md) excluded for $T<1$. At $T=1$ use the [isotropic exclusion](../axis/interior/bessel/exclusion.md) with its terminal value $D=1/\Lambda(1)$. The shift of the two second solutions is the same one used there. Both alternatives contradict existence of the sequence. This proves the theorem under the arithmetic assumptions of the two radial exclusion proofs.

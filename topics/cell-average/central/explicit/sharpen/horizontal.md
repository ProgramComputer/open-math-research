# The horizontal band at row radius 8192

We prove the second case of the [sharper localization](README.md). Assume $r\le1/2$, $R=Nv\ge8192$ and a triple. Then $S=Nu\le1.16R$. We retain the phase obstruction in the [original leading-term proof](../heads.md), with a smaller phase threshold. To handle the mixed sums we keep the dependence of their bound on the Legendre value in the other coordinate.

## 1. Separating the ranges

Use [scalar estimates (1)–(2)](README.md#1-scalar-estimates), so $\delta<5.62$. Set

$$
x=\frac{tNr}{dv},\qquad h_0=\frac{x}{\sqrt{1+x^2}},\qquad
P=\sqrt{\pi S/2}\thinspace p,\qquad Z=\sqrt{2S/\pi}\thinspace Z_N^{\mathrm{real}}(s),\qquad
q=\mathrm{arctanh}(s)+As.
$$

Then $P^2+Z^2\le1$ by [transfer (5)](../transfer.md). Since $-2\le A\le0$, $|q|\le\mathrm{arctanh}(s)\le s/u$. The second-order leading term satisfies

$$
B_0\ge .998+.998\rho h_0^2
-\frac{1.0001\rho}{v^{3/2}\sqrt{1+x^2}}
\thinspace u^{3/2}|Z-(2q/\pi)P|.
\tag{1}
$$

Indeed $Xtr^2/L^2=Xh_0^2/t\ge .998h_0^2$ and $|\beta|L\le\sqrt{2/(\pi R)}\thinspace \tau(R)$, $\tau(R)<1.0001$. Use $d/L=N/(v\sqrt{1+x^2})$. The discarded $asp$ costs at most $3/N^{3/2}$. For (5) of the sharper localization use $s u^{3/2}\le.5$ (maximize its square), $|p|\le.8/\sqrt{Nu}$ and $|J(1)|\le1.84/\sqrt R$. This costs at most $1.66\delta/R$. Together with $1-c_0\le.51\delta/N$ and the discarded $asp$ the total is below $.002$.

For $r\ge .01$, bound the loss before normalization by
$5.63(1/L)\tau(R)/\sqrt{RN}$ using $u^3(1+4q^2/\pi^2)\le u$. Here $1/L\le400$. Thus $B_0>.72$ whereas [mixed Lemma 1](mixed.md) gives $|S_1|+|S_2|\le.073\delta<.411$.

Hence $r<.01$, so $S\le1.001R$ and $1.0001v^{-3/2}<1.001$. If $u\le1/2$, the loss in (1) is at most $1.001/\sqrt2$, whereas $S\le.501R$ gives a mixed cost below $.041\delta<.231$. If $d\ge10$, the loss is at most $1.001\rho\le1.001\cdot5.63/10$ against mixed cost at most $.065\delta<.366$. Both cases contradict the triple identity.

## 2. A phase constraint for the remaining range

We claim that $u\ge1/2$, $d\le10$ imply

$$
Nr>.41\min(d,5.63).
\tag{2}
$$

Suppose the contrary. Then $y=Nr\le2.31$, $v>.99999$ and $t>.99999$. Equation (5) of the [original leading-term argument](../heads.md#2-a-lower-bound-on-the-phase-at-common-nodes) gives

$$
(t+\lambda\rho)D_n(r)+dP_N(r)/r=
F-\lambda c_0 f_0(s)-\lambda\sum_{i=1}^{m-1} a_i D_{2i}(r)W_j(1)(s).
$$

The first difference has magnitude below 2. Indeed it is $\lambda(1-c_0) f_0+e(1-hv^2)\zeta(P_{n-2}-P_n)$. Use (3) of the [mixed estimates](mixed.md) on $D_n(s)$, and $|P_k(s)|\le .8/\sqrt{ku}$ from the even energy bound. For the sum use

$$
|D_{2i}(r)|\le .91\sqrt{2i+2}/v^{3/2},\qquad
|W_j(1)(s)|\le \frac{.8}{\sqrt{2ju}}(1+1.14/(iu)).
$$

The latter follows from $z-C_j\ge iN$, $2\sqrt{j(j+1)}\le N$, and the same derivative estimate. With the bounds on $a_i$ and the sums in (8) there the cost is at most

$$
1.003\cdot5.62\cdot.91\cdot.8\sqrt2\cdot1.001
\left(\pi+2.28\cdot1.25(2.625/64+\pi/4096)\right)<19 .
$$

By Wallis, $|\xi_m|=|P_N'(0)|\ge\sqrt{2N/\pi}>72$. As in the original phase argument, on $0\le w\le r$ the scaled derivative $D_n(w)/\xi_m$ differs from $\cos(Nw)$ by less than $.001$. Indeed $(N+1/2)\arcsin w-Nw\le Nw^3+(\arcsin w)/2<.0002$, and both $(1-w^2)^{-3/4}-1$ and $\exp(3\tan(\arcsin w)/(4N))-1$ are below $10^{-6}$. Integrate to get the same error for $P_N(r)/(r\xi_m)$ versus $\sin y/y$. Therefore

$$
|(t+\lambda\rho)\cos y+d\sin(y)/y|<21/72+.012<.31 .
$$

Up to $\pi/2$ the expression is at least $2d/\pi\ge2t/\pi$. Thereafter it is at least $2\cos(2.31)+\sin(2.31)/.41>.45$ by the Taylor lower bounds through degrees 10 and 11. This proves (2).

## 3. Combining the two losses

Now $S\ge1$, $t>.99999$ and $\rho\le\min(1,5.63/d)$, so $x\ge .409\rho$ by (2). The refined first mixed cost is bounded by $.032\delta(r/L)|P|\le .181 h_0 |P|$. Combine it with the loss in (1) by Cauchy–Schwarz on $(Z,P)$. In the squared coefficient of $P$ use $(a+b)^2\le2a^2+2b^2$ and $u^3(1+8q^2/\pi^2)\le u\le1$. Thus

$$
B_0-|S_1|\ge .998+.998\rho h_0^2-
\sqrt{1.003\rho^2(1-h_0^2)+.066h_0^2}.
$$

For $\rho\le.5$ this exceeds $.49$. For $\rho\ge.5$ the expression increases in $h_0^2$. With $c=.409^2$ its lower bound at $x=.409\rho$ is

$$
.998+\frac{.998 c\rho^3}{1+c\rho^2}-
\frac{\rho\sqrt{1.003+.066c}}{\sqrt{1+c\rho^2}} .
$$

This decreases up to $\rho=1$ since $3c<.51$ and $(1+c)^{-3/2}>.79$. Its value there exceeds $.208$, while $|S_2|<.034\delta<.192$. This contradicts the identity and finishes the proof.

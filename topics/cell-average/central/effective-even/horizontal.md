# A slope cancellation and an explicit horizontal-axis bound

Mathematical argument for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). No Lean or Rocq coverage. [Independent agent-assisted review](review/README.md) passed.

Use the notation and exact reductions of [the horizontal asymptotic argument](../even-axis/horizontal.md), Sections 1–2. In particular, $n=2m$, $C_j=(2j+1)(j+1)$, $M=C_m$, $\delta=z-M$, $d=z-tM$, $a=1/z$, $b=t/z$, $\rho=\delta(z-t)/(d(z-1))$ and $0<t\le1$.

**Proposition 1.** For every even $n\ge512$ and all $0<t\le1$, set

$$
K=\frac{(2n+1)(2n-1)}{n(n-1)},\qquad
\zeta=z-C_{m-1},\qquad
e=\frac{3\delta(z-t)(1+a)}{2(1-6b)(z-1)K\zeta}. \tag{1}
$$

There are no horizontal simultaneous zeros $q(s,0)=B_e(s,0)=W_e(s,0)=0$ with $|s|<1$. This is a necessary step in the continuation approach. The statement alone gives no positivity guarantee off this axis.

Here $e$ is analytic also at zero, where $e=0$. The scalar bound below gives $e<2/n$, so the boundary argument still applies. The purpose of (1) is that the correction in the second axis test becomes exactly $\kappa=\rho(1+a)$. This removes a competing linear term. The remaining proof uses a rotation by half the phase of the top wave. Two elementary sums then compare the lower waves without a degree-dependent approximation near a multiple of $\pi$.

## 1. Coefficients

**Lemma 2.** We have $0<\delta<6$.

*Proof.* Use the decreasing secular sum in the first section of the horizontal argument at $z=M+6$ and $t=1$. Each endpoint contributes at most $1/6$. For $0<j<m$, with $i=m-j$, the term is bounded by

$$
\frac{1}{m}\frac{2}{(1+j/m)^2(2-j/m)}
\left(1+\frac{1}{4j}\right)\left(1+\frac{1}{2i}\right).
$$

Indeed $M-C_j=i(2m+2j+3)$ and $M-C_{j-1}=(i+1)(2m+2j+1)$. The three denominator improvements above the leading powers have product at least $1+7/(4m)> z/(2m^2)$. The rational function of $j/m$ is decreasing from 1. Its integral on $[0,1]$ is $1/3+(4/9)\log 2$. The extra factors therefore cost at most $(3/4+1/(4m))(1+\log m)/m$. For $m\ge256$ their sum with the integral is below $2/3$, using $\log 2<0.694$. Monotonicity in $t$ proves the claim. $\square$

Put $l_j=(2j+1)4^{-j}\binom{2j}j$, $\xi_j=(-1)^jl_j$, $N_j=2j+1$, $\lambda_j=N_j+1/2$. The Wallis bounds we need are

$$
\frac{2\lambda_j}{\pi}\le l_j^2\le\frac{2(\lambda_j+0.1)}{\pi}.
\tag{2}
$$

The ratios $l_j^2/(j+3/4)$ and $l_j^2/(j+4/5)$ decrease and increase respectively to $4/\pi$, allowing equality in the first step of the latter sequence. For monotonicity use $l_{j+1}/l_j=(2j+3)/(2j+2)$, and for the limit use Wallis's formula.

Define symmetric coefficients

$$
A(j,i)=\frac{\delta(z-t)l_j l_i}{l_m(z-C_j)(z-C_i)},\qquad
A_j=A(j,m-j)\ (1\le j<m),\qquad
B_j=A(j,m-1-j)\ (0\le j<m).
$$

All omitted indices have coefficient zero. The actual mixed weights $w_j$ are obtained by multiplying each summand $A(j,i)$ by $h_i=(z-C_i)/(z-tC_i)$, then summing at fixed $j$. In particular the pure terms $1,\rho$ are excluded from $w_j$. Write $M_A=\sum A_j$, $M_B=\sum B_j$.

**Lemma 3.** Each of the two symmetric sequences decreases to its middle on its displayed range. We have

$$
\begin{aligned}
&A_1\le4.6/n,\quad B_0\le3/n,\quad M_A\le0.334,\quad M_B\le0.340,\\
&\sum_{j=1}^{m-1}A_j/j\le14.7/n,\qquad
\sum_{j=0}^{m-1}w_j/\lambda_j\le16.8/n .
\end{aligned} \tag{3}
$$

The total variation of $w$ extended by zero is at most $4(A_1+B_0)$. This also holds when deleting $w_0$.

*Proof.* Write $D_i=z-C_i$, $m=i+j+p$ with $p=0,1$. To check monotonicity compare $A(j,i)$ with $A(j+1,i-1)$. After clearing denominators the required nonnegative polynomial is

$$
(2j+2)(2i+1)D_{j+1}D_{i-1}-(2j+3)2i D_jD_i .
$$

It vanishes at $i=j+1$. Divide by $i-j-1$ and set $i=j+1+r$. The coefficients of $j^a r^b$ are nonnegative for $0\le\delta\le6$, apart from a possible constant term $174-22\delta-2\delta^2$ when $p=1$. In that case the coefficients of $j,r$ are at least $428,214$ respectively, and $j+r\ge1$ since $m\ge256$. The [symbolic check](constants.py) lists this calculation. For the variation bound, $h_i$ is nondecreasing as a function of $j$, with values in $[0,1]$. Each modified sequence is a convex combination of suffixes and zero. Each suffix extended by zero has variation at most four times the largest original entry.

Use (2), $M-C_j=i(2m+2j+3)$ and $(m+j)(m+i)\ge2m^2$ at $i=m-j$. They give

$$
A_j\le \frac{1.70}{\sqrt m}\frac{\sqrt{(1+0.8/j)(1+0.8/i)}}{\sqrt{ji}}.
$$

Indeed the denominator improvements have product at least $1+1.5/m$, while $z/(2m^2)\le1+1.52/m$. This gives the first bound. Also $B_0\le6z/((z-1)(2n+1))<3/n$. For $1\le j<m$, $B_j<A_j$. For the sums use

$$
\sum_{j=1}^{m-1}\frac{1}{\sqrt{ji}}\le\pi-2\sqrt{2/m},\qquad
\sum_{j=1}^{m-1}\frac{1}{j\sqrt{ji}}\le \frac{3}{\sqrt m}+\frac{\pi}{m}.
$$

The first follows by integrating the convex function $1/\sqrt{x(m-x)}$ on the unit intervals centered at the indices, then subtracting both omitted ends. The second uses $1/\sqrt{1-x}\le1+x/\sqrt{1-x}$ and $\sum_{j\ge1}j^{-3/2}\le3$. For $M_A$ use the arithmetic mean to bound the square root in the numerator by $1+0.4/j+0.4/i$. For $\sum A_j/j$ bound it by $1.35$, using $i+j=m\ge256$. The last estimate follows from $\lambda_j\ge2j$ for $j\ge1$ and $\lambda_0=1.5$. $\square$

## 2. The complex equation

Take $s=\sin\phi\ge0$, $u=\cos\phi>0$. Let $Z_N$ be the real second Legendre solution from the horizontal argument. Set

$$
L_N=P_N+\frac{2\mathrm i}{\pi}Z_N,\quad
V_j=\frac{u^{3/2}}{\xi_j}L_{N_j}'(s),\quad
D=\frac{2}{\pi}\left[u^{3/2}(\mathrm{arctanh}(s)-s)+a s^3/\sqrt u\right].
$$

A simultaneous zero would satisfy

$$
V_m+p+\mathrm i q_0+\sum_{j<m}w_j V_j=0,\qquad
p=\rho u^{3/2},\quad q_0=\rho D . \tag{4}
$$

Indeed this is precisely the pair of equations of Lemma 3 of the horizontal argument with $\kappa=\rho(1+a)$ and the pure $j=0$ term combined with the right side. We use two elementary bounds for these waves.

**Lemma 4.** Write $\lambda=\lambda_j$ and

$$
F_j(\phi)=\cos(\lambda\phi)+\mathrm i\eta_j\sin(\lambda\phi),\qquad
\eta_j=\frac{2N_j(N_j+1)}{\pi\lambda l_j^2}.
$$

Then $1-0.4/\lambda^2\le\eta_j\le1$ and

$$
|V_j-F_j|\le \exp(3\tan\phi/(4\lambda))-1.
$$

For $0\le\phi\le1/2$ we also have $|V_j|\le1.13$ and

$$
|V_j-F_j|\le\phi^2\left(0.112\phi^2+\frac{3}{8}
\min\left(1,\frac{\sqrt{1+1/(4\theta^2)}+1/(2\theta)}{\theta}\right)\right),\qquad
\theta=\lambda\phi>0 . \tag{5}
$$

*Proof.* The ratio $\eta_{j+1}/\eta_j$ equals $1+3/(N_j(N_j+2)(2N_j+5))$. Compare it with the ratio of the proposed lower bounds at $j+1,j$ by clearing denominators, using $\eta_j\to1$. The [symbolic check](constants.py) verifies the inequality. Variation of constants for the Legendre derivative gives

$$
V_j=F_j+\frac34\int_0^\phi
\frac{\sin(\lambda(\phi-v))}{\lambda}\frac{V_j(v)}{\cos^2 v}\thinspace dv.
$$

The exponential estimate follows by Gronwall's inequality. For the short interval, $|V_j|$ is bounded by $\cosh(\sqrt{3/4}\thinspace \phi/\cos(1/2))<1.13$ by iterating with the kernel bounded by $\phi-v$. The resulting first bound on $|V_j-F_j|$ is $1.13(3/4)(-\log\cos\phi)\le0.444\phi^2$. Therefore

$$
|V_j(v)/\cos^2v-F_j(v)|\le(0.444\cdot1.3+1.2)v^2 .
$$

The error in the integral from this replacement is at most $0.112\phi^4$. With $F_j$ the integral term is

$$
\frac{3\phi^2}{8}\left(\frac{\sin\theta}{\theta}
+\mathrm i\eta_j\frac{\sin\theta-\theta\cos\theta}{\theta^2}\right).
$$

The factor in parentheses has modulus at most 1 by the integral bound. It is also bounded by $1/\theta$ times the norm of a unit shear with off-diagonal entry $1/\theta$, giving (5). $\square$

**Lemma 5.** Put $h=\lambda_j u$. For every $j\ge0$,

$$
|L_{N_j}(s)|\le \sqrt{\frac{2(\lambda_j+0.1)}{\pi\lambda_j^2 u}},
\qquad
\frac{\lambda_j}{\lambda_j+0.1}\le |V_j|
\le1.034\sqrt{1+1/(2h^2)} .
$$

If $nu\ge1$ and $u\le1/2$, the regularized waves

$$
V_j^\ast=V_j-\mathrm i\frac{2s(1-a C_j)}{\pi\xi_j\sqrt u}
$$

satisfy $|V_j^\ast|\le2.4$ for $0\le j\le m$.

*Proof.* For a real unit projection of $Y=\sqrt u L_{N_j}$, its energy $Y^2+(Y')^2/H$, with derivative in $\phi$ and $H=\lambda_j^2+1/(4u^2)$, decreases from $\phi=0$ by $Y''=-HY$. There the initial pair is perpendicular and has lengths $2/(\pi l_j),l_j$. By (2) every such energy is at most $2(\lambda_j+0.1)/(\pi\lambda_j^2)$. The first bound follows, as does the last bound on $|V_j|$ by projecting $Y'+(s/2u)Y$. The Wronskian $u^2|\mathrm{Im}(\overline{L_{N_j}}L_{N_j}')|=2/\pi$ gives the lower bound.

For $h\ge1$ add $\sqrt{2/(\pi h)}$ to the upper bound for $|V_j|$. For $h\le1$ integrate the Legendre equation from $s$ to 1, using the boundary value $2\mathrm i/\pi$ of $(1-x^2)L_{N_j}'(x)$ at 1. The integral of $(1-x^2)^{-1/4}$ is at most $4u^{3/2}/(3(1+s))$. After division by $l_j\sqrt u$ this integral contribution is at most $1.034\cdot4h/(3(1+s))$. The cost of changing the boundary value to $2\mathrm i s(1-a C_j)/\pi$ after division is at most

$$
\sqrt{\frac{2}{\pi h}}\left(\frac{u^2}{1+s}+h^2\right),
$$

since $C_j/z\le(\lambda_j/n)^2\le h^2$. This proves the claim. $\square$

## 3. Excluding angles above one half

For $1/2\le\phi\le\pi/3$ the free waves $\exp(\mathrm i\lambda_j\phi)$ in the mixed sum have combined magnitude at most

$$
\frac{2(A_1+B_0)}{\sin\phi}<0.063
$$

by summation by parts and Lemma 3. For all mixed waves and the top wave together the error made in using those free waves is at most

$$
\left(\frac{0.4}{1.5}+v\exp(v/1.5)\right)\frac{17.8}{n},\qquad
v=3\tan\phi/4,
$$

by Lemma 4 and (3). This is below $0.045$ up to $\phi=0.7$ and below $0.118$ up to $\pi/3$. For the pure term $|p+\mathrm i q_0|$ use $\mathrm{arctanh}(s)-s\le s^3/(3u^2)$ up to $0.7$ to obtain a bound $0.83$. On $[0.7,\pi/3]$ use the increasing function $\mathrm{arctanh}(s)-s\le\log(2+\sqrt3)-\sqrt3/2<0.46$ to obtain $0.71$. Both comparisons contradict (4) since the top free wave has modulus one.

It remains to exclude $0<u\le1/2$. First $nu\ge1$ at a zero. Indeed the derivative expansion gives $|P_{N_j}'|\le C_j$ and $|P_{n+1}''|\le P_{n+1}''(1)=M n(n+3)/4$ by applying the expansion twice. If $nu<1$, the top derivative $P_{n+1}'(s)$ is at least $0.87M$ since $1-s=u^2/(1+s)$. As $C_j/l_j$ is increasing, the mixed terms of the first test contribute at most $0.674M/l_m$ and the pure constant at most 1. They cannot cancel the top term.

Identity (1) of the horizontal argument gives the following exact version of (4):

$$
V_m^\ast+\rho(V_0^\ast-\mathrm i(2/\pi)(1+a)s u^{3/2})+\sum_{j<m}w_j V_j^\ast=0. \tag{6}
$$

The leading term has modulus above $0.998$ by Lemma 5 and $1-aC_m=\delta/z$. The term multiplied by $\rho$ has modulus below $0.54$. Indeed $0\le\mathrm{arctanh}(s)-s\le s/u$ by differentiation of the upper bound for $\mathrm{arctanh}(s)$, and $\sqrt{u^3+(4/\pi^2)us^2}<0.53$ on $u\le1/2$. The extra $a s^3/\sqrt u$ costs less than $0.001$.

To bound the mixed part at a small $u$, use the degree recurrence instead of comparing with free waves. For $j\ge1$ write

$$
A_j'=\frac{(2j+1)(2j+3)}{(4j+3)(4j+5)},\qquad
C_j'=\frac{4j(j+1)}{(4j+3)(4j+1)} .
$$

The same $A_j'$ formula is used at zero. The Legendre derivative recurrence gives

$$
s^2 V_j=A_j'(V_j-V_{j+1})+C_j'(V_j-V_{j-1}).
$$

It holds for both solutions by applying twice $(2N+1)sL_N'=NL_{N+1}'+(N+1)L_{N-1}'$, for $N\ge2$. Both $1/\xi_j$ and $C_j/\xi_j$ satisfy this recurrence at $s=1$, directly by substitution. Thus for $V_j^\ast$ the residual in the recurrence is at most $u^{3/2}(2/\pi)/l_j$. In the following sum delete $w_0$ temporarily. Since $C_j'<1/4$, $C_j'-A_{j-1}'>0$, and $\sum_{j\ge1}(C_j'-A_{j-1}')<0.1$ by the rational formulas, Lemmas 3 and 5 give

$$
\begin{aligned}
s^2\left|\sum_{j=1}^{m-1}w_j V_j^\ast\right|
&\le 4.8\sum_{j=1}^m|C_j' w_j-A_{j-1}'w_{j-1}|
+u^{3/2}\frac{2\cdot0.674}{\pi l_1}\\
&\le4.8\cdot1.1\frac{7.6}{n}+0.102 <0.181 .
\end{aligned}
$$

For instance $C_j'-A_{j-1}'=3/((4j-1)(4j+1)(4j+3))$, whose sum is below $0.1$ by separating $j=1$ and integrating the bound $1/(16j^3)$ on the remainder. Restoring $w_0$ costs at most $2.4\cdot3/n$ after division by $s^2\ge3/4$. This contradicts (6).

## 4. Comparing the two mixed sums near the axis center

Suppose $0\le\phi\le1/2$. Put $\theta=\lambda_m\phi$. We must have $\theta>\pi/2$, because for smaller angles every real part $\mathrm{Re}(V_j)$ is nonnegative by the integral equation of Lemma 4 with nonnegative kernel and nonnegative initial cosine. Also

$$
0\le q_0\le0.24\rho\phi^3 .
\tag{7}
$$

Use $\mathrm{arctanh}(s)-s\le s^3/(3u^2)$ and $u\ge\cos(1/2)$. By Lemma 5 the top wave has modulus above $0.999$. The mixed part has modulus at most $1.13\cdot0.674$ by Lemma 4. It follows that $\rho>0.23$ and $d<26.1$. Replace mixed coefficients by their symmetric versions. Their total change is at most

$$
(M_A+M_B)\frac{(1-t)M}{2n+1}\le0.018(1-\rho).
\tag{8}
$$

Here $(1-t)M\le d(1-\rho)M/(M-1)$ follows from $1-\rho=z(M-1)(1-t)/(d(z-1))$.

Choose an odd multiple $c$ of $\pi$ and $-\pi/2\le X\le\pi/2$ so that $\theta=c+2X$. In the symmetric approximation with free waves, multiply (4) by $\exp(-\mathrm i X)$. The top term becomes $-\exp(\mathrm i X)$. The two mixed groups become $\mathrm i\exp(3\mathrm i\phi/4)A$ and $\mathrm i\exp(-\mathrm i\phi/4)B$, where

$$
\begin{aligned}
A&=\sum_{j=1}^{m-1} A_j\sin((2j+3/4)\phi-X),\\
B&=\sum_{j=0}^{m-1} B_j\sin((2j+7/4)\phi-X).
\end{aligned}
$$

This follows by pairing under $j\mapsto m-j$ and $j\mapsto m-1-j$, respectively. Thus we obtain real equations with an error $(r_1,r_2)$:

$$
\begin{aligned}
(1-p)\cos X&=q_0\sin X-A\sin(3\phi/4)+B\sin(\phi/4)+r_1,\\
(1+p)\sin X&=q_0\cos X+A\cos(3\phi/4)+B\cos(\phi/4)+r_2.
\end{aligned} \tag{9}
$$

**Lemma 6.** At a simultaneous zero we have $p>0.60$, $|\sin X|<0.5$ and $\cos X>0.86$. With $T=\tan(\phi/4)$ both combined errors satisfy

$$
|r_1\pm T r_2|
\le 0.49\phi^2+0.014\phi|\sin X|+0.019(1-\rho). \tag{10}
$$

*Proof.* Split the error before rotation into the coefficient error in (8), the replacement of $V_j$ by $F_j$ in the original sum, and a purely imaginary error from replacing $\eta_j$ by 1. The last costs at most $(0.4\cdot17.8/n)\phi\le0.014\phi$ by Lemma 4 and (3). For the middle error use (5) on the mixed terms and the exponential bound for the top to get $0.272\phi^2+0.001$. Hence

$$
|\sin X|\le\frac{0.03+0.674+0.018+0.272/4+0.001+0.007}{1+p}.
$$

Since $p>0.23\cdot0.82$, we get $|\sin X|<0.672$, $\cos X>0.74$. Now the first line of (9) gives

$$
1-p\le \frac{0.03+0.375\cdot0.334+0.125\cdot0.340+0.018+0.272/4+0.001+0.007}{0.74}<0.4 .
$$

Inserting this in the preceding inequality yields $|\sin X|<0.5$. Thus $\theta\ge2\pi/3$. If $\phi\le0.01$, the bound (5) on the top costs at most $0.228\phi^2$ and on the mixed terms at most $0.253\phi^2$. If $\phi>0.01$ then $\theta>5.12$, so these costs are bounded by $0.112\phi^2$ and $0.272\phi^2$. Combining the two components multiplies the Euclidean norm by at most $\sqrt{1+T^2}<1.008$. The purely imaginary error costs at most $0.014\phi(|\sin X|+T)$. Since $T\le0.252\phi$, these estimates prove (10). $\square$

**Lemma 7.** The two free sums satisfy

$$
A\ge-0.015\phi-0.334|\sin X|,\qquad
B-A\le0.12\phi+0.057|\sin X|. \tag{11}
$$

*Proof.* For every initial sum from $j=1$ to $k$ the geometric series gives

$$
\sum_{j=1}^k\sin((2j+3/4)\phi)
\ge -\frac{1-\cos(7\phi/4)}{2\sin\phi}\ge-0.81\phi .
$$

Before applying this inequality, pair the upper half in $A$ with the lower half using the equality of the sines including the shift $-X$. Count a midpoint with weight one half in the doubled sum. Expand the shift and sum by parts on the decreasing lower half. This bounds $A$ below by $-1.62 A_1\phi-M_A|\sin X|$, proving the first estimate.

For the second estimate, multiplying $B$ by $\cos\phi$ gives the arithmetic mean of the corresponding sine at indices $j,j+1$ in $A$. Consequently

$$
A-B\cos\phi=\sum_{j=1}^{m-1}\gamma_j\sin((2j+3/4)\phi-X)-B_0\sin(3\phi/4-X),
$$

where

$$
\gamma_j=A_j-\frac{B_{j-1}+B_j}{2}
=\frac{A_j}{2}\bigl(g(j)+g(m-j)\bigr),
\qquad
g(j)=\frac{1}{2j+1}+\frac{4j-1+1/(2j+1)}{z-j(2j-1)} .
$$

The function $g$ is convex on $[1,m-1]$. The second term is a product of positive increasing convex functions. Thus $\gamma_j$ is symmetric and decreasing to its middle by Lemma 3. Also $0<g(j)\le1/(2j)+1/(m-j)$, so $\sum\gamma_j\le22.1/n$. Repeating the first bound with $\gamma_1\le A_1$ gives

$$
B-A\le(\sec\phi-1)M_A
+\sec\phi\left[(0.015+0.75 B_0)\phi+(22.1/n+B_0)|\sin X|\right].
$$

This implies (11) since $\sec\phi\le1.14$, $\sec\phi-1\le0.57\phi^2$. $\square$

## 5. The sign

The following lower bound holds with either sign:

$$
(1-p\pm q_0 T)\cos X\ge0.588\phi^2+0.70(1-\rho).
$$

Indeed $u^{3/2}\ge0.82$, $1-u^{3/2}\ge0.70\phi^2$ and $q_0T\le0.016\phi^2$ by (7). For the middle inequality one can use $u\le1-\phi^2/2+\phi^4/24$ and the second derivative bound for $x^{3/2}$ on $[\cos(1/2),1]$.

If $\sin X\ge0$, eliminate $A\cos(3\phi/4)+B\cos(\phi/4)$ in (9) by adding $T$ times the second row to the first. We get

$$
(1-p-q_0 T)\cos X+((1+p)T-q_0)\sin X
=2\sin(\phi/4)(B-A)+r_1+Tr_2 .
$$

The second term on the left is at least $0.34\phi\sin X$. By (10) and (11) the right side is at most $0.55\phi^2+0.043\phi\sin X+0.019(1-\rho)$, a contradiction.

If $\sin X<0$, subtract $T$ times the second row instead. We get

$$
(1-p+q_0 T)\cos X+((1+p)T+q_0)|\sin X|
=-\frac{\sin\phi}{\cos(\phi/4)}A+r_1-Tr_2.
$$

The second term on the left is at least $0.40\phi|\sin X|$. The right side is at most $0.506\phi^2+0.352\phi|\sin X|+0.019(1-\rho)$ by the same bounds. This contradiction finishes the proof of Proposition 1. $\square$

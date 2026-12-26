# An effective exclusion outside the endpoint regions

Supporting result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. See the [agent-assisted review](review/tail-review.md). No Lean or Rocq coverage. Use [the localization notation](../interior/corner.md) and the basis from [the finite determinant](exchange-determinant.md). In this argument the variables are ordered so $x\ge y$, hence $a=mu\le b=mv$. Write $A_i=a_i$ for the finite coefficients in the latter file, avoiding confusion with $a$.

**Proposition.** No triple along the deformation satisfies $512\le a\le b$. In particular one of the squared coordinates at a triple must exceed $1-512^2/m^2$.

The method is a finite version of the wave argument. The two complex solutions have a known minimum amplitude. In the original odd-even determinant the error from interactions between their lower layers is bounded by essentially the product of the same two one-dimensional sums that control the errors of the waves at a common zero. For very different angles, one of the two sums can be large. A single use of the first common-zero relation removes this effect in the main term.

## 1. Coefficients and wave bounds

Suppose $m\ge b\ge a\ge512$. We use $j=m-i$ and $l=m-k$. By [the scalar estimates](../../criterion.md#2-two-scalar-bounds), $\delta<3$. Indeed at $z=M+3$ the last summand is below $1/3$ and the others sum to at most

$$
\frac{.65+(1+1/(2m))(1+\log m)/m}{1-1/(2m)}<2/3.
$$

With $1\le i<m$ the same leading coefficient calculation as there yields

$$
A_i\le\frac{3.01}{i}(1+1/i)(1+1/(4j)).
\tag{1}
$$

For clarity, $A_i=\delta (z-1)(4j+1)/((z-C_i)(z-B_j))$. Replacing $z$ by $M$ in the factor after $\delta$ increases it. Now use $M-C_i=j(2m+2i+1)$, $M-B_j=(2i-1)(2m-i+1)$ and $(m+i)(2m-i)\ge2m^2$.

Use the complex second solution $Z_n=Z_n^{\mathrm{real}}-\mathrm i\pi P_n/2$ and the index convention $T_i=-u^2 Z_{2i}'$, $U_i=T_i+1-C_i/z$. We claim

$$
\begin{aligned}
|Z_{2i}(x)|&\le\frac{\sqrt\pi}{2\sqrt{iu}},&
|T_i(x)|&\ge\sqrt{\pi i u},\\
|T_i(x)|&\le\sqrt{\pi i u}\left(1+\frac{.5}{iu}\right),&
|U_i(x)|&\le\sqrt{\pi i u}\thinspace R(iu),
\end{aligned}
\qquad
R(h)=\min(4.01h,1+1.1/\sqrt h).
\tag{2}
$$

Here $1\le i\le m$. For the first bound use the energy estimate of [the localization proof](../interior/corner.md#3-bounds-and-oscillation) on each real unit projection of $Y=\sqrt{\sin\theta}Z_{2i}(\cos\theta)$. The energy $Y^2+(Y')^2/K$, $K=(2i+1/2)^2+1/(4\sin^2\theta)$, in each projection increases to $\pi/2$. At $\pi/2$ the two vectors $Y,Y'$ are perpendicular and have lengths $\pi b_i/2,1/b_i$ respectively, where $b_i=4^{-i}\binom{2i}i$. The bounds $1/\sqrt{\pi(i+1/2)}\le b_i\le 1/\sqrt{\pi i}$ follow by integrating $\sin^{2i+1}\theta\le\sin^{2i}\theta\le\sin^{2i-1}\theta$ on $[0,\pi/2]$. Thus every projection has energy at most $\pi/(4i)$.

This proves the first bound. The Wronskian gives $|\Im(\overline{Z_{2i}}T_i)|=\pi/2$ and hence the lower bound. The derivative estimate by Cauchy–Schwarz in each projection gives

$$
\frac{|T_i|}{\sqrt{\pi i u}}\le\sqrt{(1+1/(4i))^2+(1+x^2)/(16i^2u^2)} .
$$

This is at most $1+.5/h$ with $h=iu$, and at most $1+.36/h$ when $h\ge .5$ by squaring. Thus $|U_i|/\sqrt{\pi iu}\le1+1.1/\sqrt h$ for $h\ge .5$. For $h\le1$ integrate the differential equation from $x$ to 1 using

$$
\int_x^1(1-t^2)^{-1/4}dt\le\frac{4u^{3/2}}{3(1+x)}.
$$

This gives $|T_i+1|/\sqrt{\pi i u}\le4(2i+1)u/(3(1+x))\le4h$. Since $C_i/z\le1.5h^2/a^2$ we obtain the other bound in (2). The two ranges overlap and $4.01h$ dominates the second bound for $h\ge1$, while it is smaller for $h\le.5$. Also $R(h)\le2.5$.

We use $L_j$ from [the finite determinant](exchange-determinant.md). Its formula and (2) give for $1\le j=m-i<m$

$$
|L_j(x)|\le \frac{\sqrt\pi u^2}{2\sqrt{ju}}D_j(u),\qquad
D_j(u)=1+\frac{1.002}{(2i+1)u}.
\tag{3}
$$

Indeed $z-B_{j-1}\ge(2i+1)(m+j)$ and $(2j+1/u)/(m+j)\le1+1/a$. Since $\Im U_i=\pi u^2 c_i/2$ and $\Im L_j=\pi u^2 W_j/2$, we also have $|W_j(x)|\le D_j(u)/\sqrt{\pi ju}$ and

$$
|U_i W_l-c_i L_l|\le\sqrt{i/l}\thinspace R(iu)D_l(u)\qquad (1\le i,l<m).
\tag{4}
$$

This last determinant is the imaginary part of the product $\overline U_i L_l$ times $2/(\pi u^2)$. The estimate uses the product of the two amplitudes only once.

## 2. A one-dimensional majorant

For $p,q\in(0,1]$ and $P=mp,Q=mq\ge512$ define

$$
B(p,q)=\sum_{i=1}^{m-1} A_i \sqrt{i/j}\thinspace R(ip)D_j(q).
$$

Then

$$
B(p,q)\le 13.10+1.16\frac{\sqrt{512P}}{Q}.
\tag{5}
$$

Here are details of the constants. Put $w_i=(1+1/i)(1+1/(4j))/\sqrt{ij}$. As in [the scalar estimates](../../criterion.md#2-two-scalar-bounds), $\sum 1/\sqrt{ij}\le\pi$, $\sum 1/(i\sqrt{ij})\le 3\sqrt{2/m}+2\pi/m$. Using $R\le2.5$, the extra factors in $w_i$ therefore cost at most $1.251\cdot2.5(3\sqrt{2/m}+2\pi/m)$ in the sum $\sum w_i R(ip)$. To bound the remaining excess over $\pi$, use $R(ip)-1\le1.5$ on $i\le1/p$, giving $3/\sqrt{P-1}$. On $i>1/p$ use $R(ip)-1\le1.1/\sqrt{ip}$, giving $1.1(3+\log P)/\sqrt P$ since

$$
\frac1{\sqrt{1-s}}\le1+\frac{s}{\sqrt{1-s}},\qquad
\sum_{i>1/p}^{m-1}\frac1i\le1+\log P,\qquad
\sum_{i=1}^{m-1}\frac1{\sqrt{1-i/m}}\le2m.
$$

Multiplication by $3.01$ gives the constant $13.10$ by evaluating the decreasing bounds at 512.

For the other summand eliminate $1+1/i$ by $(1+1/i)/(2i+1)\le 2/(3i)$. For $A,B>0$ the elementary estimate

$$
\sum_{i<m}\frac{\min(A,B/(ip))}{\sqrt{ij}}
\le \frac{4\sqrt{AB}}{\sqrt P}+\frac{2B}{P}
\tag{6}
$$

holds as follows. If $B/(Ap)\ge m$, the full sum is at most $\pi A$ by the preceding estimate. Otherwise apply $1/\sqrt{1-s}\le1+s/\sqrt{1-s}$. Integrating the decreasing function $\min(A,B/(tp))/\sqrt{mt}$ over $0<t<m$ bounds the first part by $4\sqrt{AB/P}-2B/P$. The second part is at most $(B/P)\sum_{i<m}1/\sqrt{ij}\le\pi B/P$. Their sum proves (6). Use $(A,B)=(4.01,2.5)$. With $j\ge m/2$ the extra multiplier $1/(4j)$ costs at most .001 times (6). For $j<m/2$, $\min(A,B/(ip))\le 5/P$, so this extra part costs at most $(5/(4P))(3\sqrt{2/m}+2\pi/m)$. We have proved

$$
\sum w_i R(ip)/((2i+1)p)\le .381\sqrt{512/P}.
\tag{7}
$$

Indeed substitute $m=P=512$ in the upper bound after multiplying by $\sqrt{P/512}$. Multiplying (7) by $3.01\cdot1.002\cdot p/q$ proves (5).

## 3. The two main factors at a common zero

Let

$$
F_x=\sum_{i=1}^m A_i U_i(x)W_j(y),\qquad
F_y=\sum_{i=1}^m A_i U_i(y)W_j(x).
$$

The bound $B(u,v)<14.3$ gives

$$
|F_x|/\sqrt{\pi a}\ge1-14.3/\sqrt{\pi b}-.001>.64.
$$

The .001 accounts for $U_m-T_m=\delta/z$. The reverse estimate needs care because (5) grows with $b$ when its arguments are swapped. We prove

$$
|F_y|/\sqrt{\pi b}>.58.
\tag{8}
$$

The relation $q(x,y)=0$ gives $|c_m(x)|\le2\sqrt{a/b}B(u,v)/(\pi u^2)$. Consequently

$$
\sqrt{\pi m u}|W_m(x)|
\le\frac{B(u,v)}{u\sqrt{\pi b}}+\frac{\delta}{2m}
\tag{9}
$$

using $W_m=(x c_m+\delta P_{2m})/(2m+\delta)$ and the imaginary part bound on $P_{2m}$ in (2).

For $1\le j=m-i<m$ we have

$$
\sqrt{\pi ju}|W_j(x)|
\le 1+\min(1.1,.51/(iu))
+\frac{2.01}{2i+1}\sqrt{\pi mu}|W_m(x)|.
\tag{10}
$$

To see this, combine (3) with the difference $W_j-(2m+\delta)W_m/(z-B_{j-1})$. Its numerator is $x(c_j-c_m)+(z-C_j)P_{2j}-\delta P_{2m}$. The last two terms contribute at most 1 after normalization since $z-C_j+\delta\le z-B_{j-1}$ when $2j\ge\delta$. The derivative difference is a sum of $(4k-1)P_{2k-1}$ over $j<k\le m$, with an overall minus sign. The same projection estimate as in (2) applied to the real $P_{2k-1}$ gives $|P_{2k-1}|\le 1/\sqrt{\pi(k-1/2)u}$ by $|P_{2k-1}'(0)|=2k b_k$ and the Wallis bound at $k$. Hence $(4k-1)|P_{2k-1}|\le4.25\sqrt{m/(\pi u)}$. This gives a contribution at most $4.25i\sqrt{mj}/((2i+1)(m+j))\le1.063$. If $2j<\delta$ the additional amount from the two undifferentiated polynomials is at most $1/(z-B_0)<.001$. Finally $(2m+\delta)/(z-B_{j-1})\le2.01/(2i+1)$, proving (10).

In the estimate for $F_y$, the 1 in (10) contributes at most $13.10/\sqrt{\pi a}$ by Section 2. The minimum contributes at most $2.54/\sqrt{\pi a}$, using $R\le2.5$, $w_i\le2.5/\sqrt{ij}$ and (6) with $A=1.1,B=.51,p=u$ and the factor 3.01 from (1). For the last term use (7) with $p=v$, followed by (9). Its numerator before division by $\sqrt{\pi a}$ is at most

$$
3.01\cdot2.01\cdot .381\sqrt{512/b}\thinspace v
\left(\frac{14.3}{u\sqrt{\pi b}}+\frac3{2m}\right)<.85 .
$$

Here $v/u=b/a$ and $a\ge512$. Thus (8) follows by $1-.001-(13.10+2.54+.85)/\sqrt{512\pi}>.58$.

## 4. Controlling the determinant

Use [the original determinant](../interior/corner.md#2-a-two-variable-determinant) at a triple. Group its columns in the $W_j$ basis. For its paired entry at $y$, use

$$
D_{kj}^\ast(y)=\begin{cases}
T_k(y)W_j(y)+(1-C_k/z)W_j(1)& j\le k,\\
c_k(y)L_j(y)& j>k.
\end{cases}
$$

Indeed the first branch follows by linearity on lower powers, and the second by $\mu_z$-orthogonality of $W_j$ to the divided difference of $c_k$, whose degree is at most $2k-2$. Put $R_{kj}^{\ast}=D_{kj}^{\ast}-U_k W_j$. For $1\le k,j<m$,

$$
|R_{kj}^{\ast}(y)|\le2\sqrt{k/j} R(kv)D_j(v).
$$

For $j>k$ use (4). For $j\le k$, $R_{kj}^{\ast}=(1-C_k/z)(W_j(1)-W_j(y))$. Here $(1-C_k/z)W_j(1)\le1$, and by the Legendre expansion the relative difference from $W_j(1)$ is at most $\min(2,3(jv)^2)\le2R(kv)$.

The determinant contraction with $U_k W_j$ in place of the paired entry is exactly $F_x F_y$ since the other part contains $q(x,y)=0$. The error for the inner indices is bounded by $2 B(u,v)B(v,u)$ using (4) and the last estimate. After division by $\pi\sqrt{ab}$ this costs at most

$$
\frac{2\cdot14.3\cdot(13.10+1.16\sqrt{512b}/a)}{\pi\sqrt{ab}}<.255.
$$

For $j=0$ the remainder $R_{k0}^{\ast}$ vanishes. For $k=m,j>0$, $|R_{mj}^{\ast}|\le2(\delta/z)W_j(1)$ and $l=0$. The remaining bracket satisfies

$$
|U_i(x)-c_i(x)L_0(x)|
\le2.5\sqrt{\pi a}\left[1+\frac2\pi(\log(2m/a)+\pi/2+1)\right]
$$

because $|L_0|/u^2\le\mathrm{arctanh}(x)+\pi/2+x/(zu^2)$. By $W_j(1)\le 1.001m/i$, (1) gives $\sum_{i<m}A_i W_j(1)<13m$. Thus this last error, divided by $\pi\sqrt{ab}$, is below .02 by $m\ge a\ge512$ and $\log(2m/a)\le m/512$.

Finally the explicit endpoint term has absolute value bounded by $2\gamma q(1,1)$. Indeed $q$ has nonnegative Legendre coefficients. By the scalar equation, $\gamma q(1,1)=\delta^2(1-1/z)^2\sum_i r_i(z)$. The scaled last term $(1-1/z)^2r_m(z)$ is below $1/\delta$, and the others sum to less than $2/3$. Hence $\gamma q(1,1)\le\delta^2(1/\delta+2/3)\le9$, so this costs less than .012 after normalization. In total the error is at most $.255+.02+.012<.64\cdot.58$. The determinant therefore cannot vanish. This proves the proposition.

# An effective mixed-scale bound

Supporting result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. See the [agent-assisted review](review/unequal-review.md). No Lean or Rocq coverage. Use [the preceding tail proof](tail.md), including its notation and Section 4 determinant. This proof has no floating-point dependencies.

**Proposition.** If $x\ge y$ at an interior triple then $b=m\sqrt{1-y^2}<10^{10}$. In particular both radii are bounded explicitly. The number is a coarse proof bound. It is too large to serve as the cutoff in a direct finite calculation.

The main difficulty is the factor $1/(ku)$ in the envelope of $L_{m-k}(x)$ when $u$ is very small. We split out the top derivative which generates it. After the split the remaining factors admit absolute bounds, and the offending term is a product of partial sums. One summation by parts removes its large contribution. Exactly the same summation trick bounds the top derivative at a common zero.

## 1. Parameters

Suppose $b\ge10^{10}$. By [the tail proof](tail.md), $a<512$. In particular $m\ge10^{10}$, $\delta<3$. Its bound (1) gives

$$
A_i\le7.6/i,\quad
\sum_{i<m} A_i\sqrt{i/m}\le15.2,\quad
\sum_{i<m} A_i\sqrt{i/j}\le9.6.
$$

All sums in this proof start at 1 unless otherwise noted. Here $j=m-i$ as before. For the last inequality use the bound on $\sum w_i$ in Section 2 there. By its (3) and $C_i/M\le1.5(i/m)^2$,

$$
\left|q(1,y)/M-1\right|
\le 1.5(1+1/b)\cdot9.6/\sqrt{\pi b}<.01.
$$

Also $q(1,1)/M\le 3.01$ by the scalar bound of the earlier argument. Indeed $q(1,1)=\delta(z-1)\sum r_i(z)$ and $\delta(z-1)r_m(z)\le z$. The derivative in the first variable is bounded by $M q(1,1)$ by the nonnegative Legendre expansion. A zero requires $1-x\ge .99/(3.01M)$ and therefore $a\ge1/4$.

For the arguments at $y$ we keep all the wave estimates from the tail proof. At $x$ use that proof's inequalities (2) and (4) with the replacements

$$
R(iu)\longrightarrow R_x(iu)=\min(12iu,4),\qquad
1.002\longrightarrow 1+1/a\le 5
$$

in the definition of $D_j(u)$. Indeed the only term for small $a$ in the estimate on $U_i$ is $C_i/z$ divided by $\sqrt{\pi i u}$. It is at most $1.5 iu/(\sqrt\pi a^{3/2})$ when $i\le m$. For $iu\ge1/3$, $1+.5/(iu)+1/\sqrt{\pi iu}<4$. We will not need (5) of that proof. Instead

$$
B(u,v)=\sum_{i<m}A_i\sqrt{i/j}\thinspace R_x(iu)D_j(v)
\le9.6(4+6.02u/v)<39 .
\tag{1}
$$

In particular $|F_x|/\sqrt{\pi a}>.99$.

## 2. A uniform partial sum estimate

Take $f_0=0$ and suppose

$$
|f_i-f_{i-1}|\le C u\sqrt{i/m},\qquad
|f_i|\le C (m-i)u\quad(1\le i<m).
\tag{2}
$$

For $G_j=L_j(y)$ or $v^2 W_j(y)$ and $r<m$,

$$
\left|\sum_{i\le r} A_i f_i G_{m-i}\right|\le 1000 C\frac{u\sqrt b}{m}.
\tag{3}
$$

To verify this claim use $h_j=(4j+1)z/(z-B_j)$ and $P_j^\ast=\sum_{l=0}^{j} h_l G_l$. The two expressions for $P_j^\ast$ are

$$
\frac z{z-B_j}
\begin{cases}
-v^2 Z_{2j+1}'(y)+y(1-B_j/z),\\
v^2 P_{2j+1}'(y).
\end{cases}
$$

They follow by reproduction and the divided difference of the endpoint kernel. For $j\ge1$, $|P_j^\ast|\le40 (m/i)\sqrt{jv}$, $i=m-j$. Here and below the bound for $P_{j-1}^\ast$ with the same right side holds as well. For details, the energy computation from (2) of [the tail estimate](tail.md) gives

$$
|Z_{2k-1}(y)|\le\frac{\sqrt\pi}{2\sqrt{(k-1/2)v}}.
$$

At $\pi/2$ the two orthogonal lengths for degree $2k-1$ are $1/(2k b_k)$ and $\pi k b_k$ by the recurrence at zero. Apply the same two Wallis bounds. If $jv\ge1$ the derivative energy bound gives $v^2|Z_{2j+1}'|\le 6\sqrt{jv}$ by the projection argument there. If $jv\le1$, integration of the Legendre differential equation as there gives $|1-v^2 Z_{2j+1}'|\le 15(jv)^{3/2}$. In both ranges use $|1-y|\le v^2$ and $B_j/z\le3(jv)^2/b^2$ in the smaller range. The derivative of $P$ follows by taking the imaginary part. Finally $z/(z-B_j)\le 2.01m/i$. For $j-1=0$, use $P_0^\ast=h_0 L_0(y)$ or $h_0 v^2$ and $v^2\log(2/v)\le 2\sqrt v$.

Write $d_i=\gamma z/(z-C_i)\le3/(2mj)$. Since $A_i G_j=d_i(P_j^\ast-P_{j-1}^\ast)$, summation by parts uses

$$
|d_i f_i-d_{i-1}f_{i-1}|\le 3d_i C u\sqrt{i/m}.
$$

Indeed $(d_i-d_{i-1})/d_i=(4i-1)/(z-C_{i-1})\le2i/(m(j+1))$. Thus the sum of the differences times $P_j^\ast$ costs at most $180\pi C u\sqrt b/m$ by $\sum 1/\sqrt{ij}\le\pi$. At the final boundary index $i=r$ use $|f_i|\le C u\min(i\sqrt{i/m},j)$, giving $|d_i f_i P_{j-1}^\ast|\le120 C u\sqrt b/m$ by separating $i\le m/2$ and $i>m/2$. This proves (3).

Two applications use $C=100$. The first is

$$
f_i=u^2(c_i(x)-(C_i/M)c_m(x))/\sqrt a .
$$

The second is

$$
f_i= u^2\omega_i/a,\qquad \omega_i=U_i(x)c_m(x)-c_i(x)T_m(x).
$$

For both arrays the differences are at most $80u\sqrt{i/m}$. Indeed

$$
c_i-c_{i-1}=(4i-1)P_{2i-1},\qquad
U_i-U_{i-1}=-(4i-1)(u^2 Z_{2i-1}+1/z)
$$

from the differentiated Legendre recurrences. The initial values are $c_0=U_0=0$. The odd-degree estimate gives $u^2|c_i-c_{i-1}|\le2.5u\sqrt{iu}$ and $|U_i-U_{i-1}|\le20u\sqrt{iu}$ since $2i/m^2\le16u\sqrt{iu}$. Use $|T_m|\le3\sqrt{\pi a}$ and $u^2\omega_i=(2/\pi)\Im(\overline U_i T_m)$. At $i=m$ the first array is zero and the second is bounded by $u$ since $U_m-T_m=\delta/z$. Summing the differences backwards proves (2). For the first array the full sum in (3) with $G_j=v^2 W_j$ equals $-v^2 u^2 c_m(x)q(1,y)/(M\sqrt a)$ at a common zero. Hence

$$
u^2|c_m(x)|/\sqrt a \le 1.1\cdot10^5 a/b^{3/2}.
\tag{4}
$$

For the second array (3) yields

$$
\left|\sum_{i\le r} A_i\omega_i L_j(y)\right|,\quad
v^2\left|\sum_{i\le r} A_i\omega_i W_j(y)\right|
\le10^5\sqrt b.
\tag{5}
$$

## 3. A split for the large endpoint terms

Put $l=m-k$, $1\le k<m$, and $d_l^\ast=z-B_{l-1}\ge2km$. Define

$$
V_k=W_l(x)-x c_m(x)/d_l^\ast,\qquad
N_k=L_l(x)-x T_m(x)/d_l^\ast.
$$

The derivative difference $c_l-c_m$ is the short end sum of odd Legendre polynomials as in the proof of (10) of the tail estimate. For $N_k$ the same identity uses $T_l-T_m=u^2\sum_{h=l+1}^m(4h-1) Z_{2h-1}$. The odd-degree estimate and $d_l^\ast\ge(2k+1)(m+l)$ give

$$
|N_k|\le\frac{2.1\sqrt\pi u^2}{2\sqrt{lu}},\qquad
V_k=\frac2{\pi u^2}\Im N_k.
\tag{6}
$$

Indeed the undifferentiated term contributes at most 1 in these normalized units and the derivative difference contributes at most $4.25 k\sqrt{ml}/((2k+1)(m+l))<1.1$.

For summation by parts we also need

$$
|V_k|\le\min(12ku,2),\qquad |V_{k+1}-V_k|\le 100u\quad(k<m-1).
\tag{7}
$$

For this use the averaging formula

$$
V_k=\frac{\delta P_{2l}(x)+\sum_{h=l+1}^m(4h-1)(P_{2l}(x)-xP_{2h-1}(x))}{d_l^\ast}.
$$

The numerator weights sum to $z-C_l\le d_l^\ast$. Adjacent Legendre values differ by at most $2u$. To check this, the vector $(P_n,uP_n'/n)$ has norm at most 1 by the recurrence in [the localization proof](../interior/corner.md#3-bounds-and-oscillation), and $P_{n+1}=xP_n-u^2P_n'/(n+1)$. Thus each difference in the numerator costs at most $5ku$. Also $\delta/d_l^\ast\le 1.5/m\le6u$. This proves the first bound. To pass to $k+1$, the old terms change through $P_{2l-2}-P_{2l}$ by at most $4u$ after division. The new term with $h=l$ costs at most $3u$ after division. The change from the denominator is bounded by $|V_k|4m/d_{l-1}^\ast\le24u$, as required.

An elementary weighted sum will be useful.

$$
\sum_{k<m}\frac{A_k}{d_l^\ast}\sqrt{kv}\thinspace R(kv)\le 50 v/m.
\tag{8}
$$

By $A_k\le7.6/k$ it suffices to integrate the decreasing envelope $\min(4.01vt,2.5)t^{-3/2}$ from zero to infinity, giving $4\sqrt{4.01\cdot2.5 v}$.

## 4. The second main factor

In $F_y=U_m(y)+\sum_{k<m} A_k W_l(x) U_k(y)$ split off $x c_m(x)/d_l^\ast$. By (4), (8) its contribution divided by $\sqrt{\pi b}$ is at most

$$
50\cdot1.1\cdot10^5/(b\sqrt a)<.002 .
$$

In the remaining sum with $V_k$ the constants $1-C_k/z$ cost at most 210 before normalization. Indeed apply (7), summing the bound $12ku$ for $k\le1/u$ and 2 on the rest, using $1+\log(512)$ as a bound for the latter harmonic sum.

To bound the remaining terms apply summation by parts with

$$
T_k(y)=\frac{2k(2k+1)}{4k+1}(Z_{2k+1}(y)-Z_{2k-1}(y)).
$$

The factor $p_k=A_k\cdot2k(2k+1)/(4k+1)$ is bounded by 10 and its total variation, including extension by zero at the ends, is at most 120. Indeed the bound (1) in the preceding tail proof holds on the entire real interval $[1,m-1]$. This positive rational function has numerator and denominator of degrees at most 5 each and no poles there. Its derivative has at most nine roots unless it vanishes identically. Now use (7) and $|Z_{2k-1}(y)|\le2/\sqrt{kv}$. The terms from differences of $p_k$, including both ends, cost at most $120\cdot24 a/\sqrt b$. The terms from differences of $V_k$ cost at most $10\cdot100u\cdot4\sqrt{m/v}=4000 a/\sqrt b$. The two estimates also apply at the shifted odd index $2k+1$. Hence

$$
|F_y|/\sqrt{\pi b}\ge 1-.001-.002-210/\sqrt{\pi b}-7000a/(\sqrt\pi b)>.98.
$$

## 5. The paired remainder

Use the determinant expansion in Section 4 of [the tail proof](tail.md). For inner indices, its error from $F_xF_y$ is the sum of $A_i A_k R_{kj}^{\ast}(y)$ times

$$
U_i(x)V_k-c_i(x) N_k + x\omega_i/d_l^\ast.
$$

The first two terms together are controlled by (6), exactly as in that proof but with the constant 2.1 replacing $D_l(u)$. After division by $\pi\sqrt{ab}$ the resulting bound is

$$
2\cdot39\cdot(2.1\cdot2.5\cdot9.6)/(\pi\sqrt{ab})<.026.
$$

For the last term there are two regions.

* For $k\ge j$ we have $|R_{kj}^{\ast}|\le 2$. By (2) applied to $\omega_i$, $u^2|\omega_i|/a\le 150uj\sqrt{i/m}$, using the forward sum for $i\le m/2$ and the backward sum for $i>m/2$. Thus $|\omega_i|/d_l^\ast\le75\sqrt{i/m}\thinspace j/k$. Summing first in $k$ uses $\sum_{k\ge j} A_k j/k\le15.2$, since $j\sum_{k\ge j}k^{-2}\le2$. After normalization this region costs at most $150\cdot15.2^2/(\pi\sqrt{ab})<.221$.
* For $k<j$ the paired remainder is $c_k(y)L_j(y)-U_k(y)W_j(y)$. Fix $k$ and sum in $i$ first, up to $m-k-1$. The two partial sums in (5) give a bound $4\cdot10^5\sqrt b\sqrt{kv}\thinspace  R(kv)/v^2$. The rest of the sum over $k$ uses (8). After normalization the bound is $2\cdot10^7/(\pi b\sqrt a)<.002$.

Finally $j=0$ again gives zero. For $k=m,j>0$ use the last estimate in Section 4 of the tail proof with 4 in place of 2.5, $\log(2m/a)\le\log(8m)$ and $1/(zu^2)\le8$. The normalized cost is less than .001 since $m\ge10^{10}$. The explicit endpoint term costs at most $18/(\pi\sqrt{ab})<.001$. The errors total less than $.26<.99\cdot.98$, so the determinant cannot vanish.

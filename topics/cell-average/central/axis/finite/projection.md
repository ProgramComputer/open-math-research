# A polynomial version of the finite test and a smaller compact region

Research result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/projection-review.md) checked the corrected argument. No Lean or Rocq coverage. Uses [the finite exchange determinant](exchange-determinant.md) and [the first tail estimate](tail.md).

**Theorem.** If an interior triple exists, order its coordinates so $x\ge y$. Its angular sines $u=\sqrt{1-x^2}$ and $v=\sqrt{1-y^2}$ must satisfy

$$
0<a=mu<512,\qquad a\le b=mv<4096.
$$

This replaces the large auxiliary bound in [the mixed estimate](unequal.md). The proof also gives a polynomial positivity test for the remaining compact region, without any logarithms or second Legendre solutions in the final test. This is still a reduction. No uniform proof on the compact region or numerical cutoff in $m$ is claimed.

The idea is to remove the second solutions by taking their Wronskian with $P_{2m}$. Then the top determinant entry is constant. The other entries are short transfers between Legendre degrees. The only transfer that lacks a small factor involves the top derivative. Its large part cancels by the exchange identity.

## 1. The polynomial projection

Use the notation $a_i,R_i,T_i,U_i,W_i,L_i$ of [the exchange proof](exchange-determinant.md). Write $A_i=a_i$, $j=m-i$, $l=m-r$, $k=2m+\delta$, $p=P_{2m}$ and $g_i^\ast=z-B_{i-1}$. Here $k$ is a scalar, not an index. For a variable $X$ write $s_X=1-X^2$. Let $Z_n$ be the complex second solution in that proof, with imaginary part $-\pi P_n/2$. Define

$$
\begin{aligned}
\theta_i(X)&=-p(X)T_i(X)-s_X Z_{2m}(X)c_i(X),\\
H_i(X)&=\theta_i(X)-(1-C_i/z)p(X),\\
\xi_i(X)&=-p(X)L_i(X)-s_X Z_{2m}(X)W_i(X).
\end{aligned}
$$

The imaginary parts vanish. In particular $\theta_m=1$ and $\xi_m=X/k$ by the Wronskian.

**Lemma 1.** The functions $\theta_i,\xi_i/X$ are even polynomials of degree at most $2(m-i)$. Moreover $\theta_i$ is a convex combination of the Chebyshev polynomials of even degrees through $2(m-i)$.

*Proof.* For $n\ge1$, a Legendre solution $f_n$ transfers from $n$ to $n+1$ as

$$
\binom{f_{n+1}}{\sqrt{s_X} f_{n+1}'/(n+1)}=
\begin{pmatrix} X&-\sqrt{s_X}\\
\sqrt{s_X}&X \end{pmatrix}
\begin{pmatrix}1&0\\
0&n/(n+1)\end{pmatrix}
\binom{f_n}{\sqrt{s_X} f_n'/n}.
$$

This holds for $P$ and $Z$. For $n=0$ use second entry $\sqrt{s_X} f'_0$ in the initial column and replace the diagonal matrix at this step by the identity. The formulas for $P_1$ and $Z_1$ verify this convention. Write $A,B$ for the top row of the transfer from $2i$ to $2m$, and put $d_i=2i$ for $i>0$, $d_0=1$. Applying the transfer to $P$ and $Z$ and using the Wronskian gives

$$
\theta_i=A,\qquad
s_X(p Z_{2i}-Z_{2m}P_{2i})=-\sqrt{s_X} B/d_i,
\qquad
\xi_i=\frac{X\theta_i-(z-C_i)\sqrt{s_X}B/d_i}{g_i^\ast}.
$$

Each diagonal matrix in the transfer is a convex combination of the identity and reflection in the first axis. Hence the first row of the transfer is a convex combination of rows $(\cos(N\arccos X),\pm\sin(N\arccos X))$ with even $N$ of absolute value at most $2(m-i)$. This proves the assertion since $\sqrt{s_X}\sin(N\arccos X)$ is an odd polynomial for even $N$.

Let $D_i(x)=\xi_i(x)/x$ with the continuous value at zero. Use $\widetilde W_j$ and the denominator $H(y)>0$ of the exchange proof, for $m\ge4$. The following real expression vanishes at every interior triple.

$$
\begin{aligned}
A &=2m/k+\Delta,\qquad \Delta=\sum_{i=1}^{m-1} R_iD_i(x) W_j(y),\\
B &= H_m(y)+\sum_{i=1}^{m-1} A_i\widetilde W_j(x,y) H_i(y),\\
E &=-\frac{2m\delta}{k}D_0(x)p(y)[1-W_m(y)/W_m(1)]
-\gamma p(x)p(y)[q(1,y)-yq(y,1)],\\
J &=2m\sum_{i=1}^{m-1} A_i D_j(x) G_{im}(y),\\
K &=\sum_{1\le i<l<m}R_i A_r
[D_i(x)W_l(x)-W_i(x)D_l(x)] G_{rj}(y),\\
G_{rj}(y)&=c_r(y)\xi_j(y)-H_r(y) W_j(y),\\
F&=AB+E+J+K.
\end{aligned}
\tag{1}
$$

To derive (1), first drop the term proportional to $q(x,y)$ in [the complex extension](exchange-determinant.md#a-complex-extension-for-a-uniform-test). It vanishes at a common zero. In each coordinate $X$ choose the same second solution $Z$ as in the definitions above and shift every $Z_n$ by $\eta_X P_n$. The two constants $\eta_x,\eta_y$ are independent of each other and are held fixed under differentiation. The exchange proof applies to these choices. In particular the shifted $U_i$ and $L_i$ are $U_i-\eta_X s_X c_i$ and $L_i-\eta_X s_X W_i$.

At a triple the identity holds for all shifts and is affine in each shift separately. Homogenize it in each coordinate. Replace $1$ and $\eta_X$ in that coordinate by $-p(X)$ and $Z_{2m}(X)$ respectively. The shifted $U_i$ and $L_i$ then become $H_i$ and $\xi_i$. The term independent of both shifts acquires $p(x)p(y)$. This proves (1) even if $p(x)p(y)=0$.

By clearing the single positive denominator $H(y)$, (1) gives a polynomial in $x^2,y^2$ of degrees at most $2m,3m$ respectively for fixed $z$. The signs on $0\le y\le x\le1$ can also be checked by setting $x=\cos\theta,y=x\cos\phi$, $0\le\theta,\phi\le\pi/2$. This gives a trigonometric polynomial in $2\theta,2\phi$ of degrees at most $5m,3m$ on a rectangle. Strict positivity of this polynomial is a sufficient test. No necessity for positivity away from the common zeros is asserted.

## 2. Bounds in the mixed region

Assume $b\ge4096$. By the first tail estimate $a<512$, hence $u/v\le1/8$, $x>.992$, $m\ge4096$ and $\delta<3$. We use the following coefficient estimates, with sums over $1\le i<m$.

$$
A_i\le7.6/i,\qquad \sum A_i\sqrt{i/j}\le 9.6,\qquad
|R_i|\le4.7/\min(i,j).
\tag{2}
$$

The first bound follows from (1) of [the tail proof](tail.md). For the second, retain the two omitted endpoint intervals in the convexity estimate. Integrating on the unit intervals centered at $1,\ldots,m-1$ gives

$$
\sum_{i=1}^{m-1}\frac1{\sqrt{ij}}
\le\int_{1/2}^{m-1/2}\frac{dt}{\sqrt{t(m-t)}}
\le\pi-2\sqrt{2/m}.
$$

Each omitted interval contributes at least $\sqrt{2/m}$. The estimate for the other terms of $\sum w_i$ in Section 2 of the tail proof therefore gives

$$
\sum A_i\sqrt{i/j}
\le 3.01\left[\pi-2\sqrt{2/m}
+1.251\left(3\sqrt{2/m}+2\pi/m\right)\right]<9.6
$$

by monotonicity for $m\ge4096$. For the last take $i>j$ by symmetry, and use the proof of positivity of the denominator in the exchange note. The factor in front of $g_j(M)-g_i(M)$ in that bound is at most

$$
3.001\cdot 2.002\cdot (4j+1)/(2j-1)
$$

with $3(M+2)$ in place of $4(M+3)$. The difference is at most

$$
\frac{2C_i}{(4i+1)(M-C_i)}-
\frac1{2(4j+1)}+\frac1{2(4i+1)}\le .251/j.
$$

For $j=1$ the last upper bound improves to $.151$. These imply (2).

Write $R(h)=\min(4.01h,1+1.1/\sqrt h)$ and $d_j(v)=1+1.002/((2i+1)v)$ as in that tail argument. By multiplying the wave bounds there by $2|Z_{2m}(y)|/\pi\le1/\sqrt{\pi b}$ we obtain

$$
|H_r(y)|\le \sqrt{r/m}\thinspace R(rv),\quad
|W_j(y)|\le\frac{d_j(v)}{\sqrt{\pi jv}},\quad
|G_{rj}(y)|\le\frac{\sqrt{r/j}}{\sqrt{\pi b}}R(rv)d_j(v).
\tag{3}
$$

Indeed $H_r=-(2/\pi)\Im(\overline{Z_{2m}} U_r)$ and $G_{rj}=p(y)(U_r W_j-c_r L_j)$. The estimates of the tail proof for index $j=m$ use $d_m(v)=1.01/v$ here. To check this sharper choice, use $L_m=(y T_m-\delta v^2 Z_{2m})/k$ and (2) of the tail proof. Also $R\le2.5$ and

$$
\sum A_i\sqrt{i/j}R(iv)\le13.10,\quad
\sum\frac{A_i}{g_j^\ast}\sqrt{iv}\thinspace R(iv)\le50v/m .
\tag{4}
$$

The first is [the first part of the majorant](tail.md#2-a-one-dimensional-majorant). The second is the integral estimate (8) of [the mixed bound](unequal.md), which uses only $g_j^\ast\ge2im$ and $A_i\le7.6/i$.

The two endpoint subtractions we need are

$$
V_j=W_j(x)-\alpha_j W_m(x),\qquad
N_j=D_j(x)-1/g_j^\ast,\qquad \alpha_j=k/g_j^\ast.
$$

They satisfy

$$
|V_j|\le\min(2,2i u),\qquad
|V_{j-1}-V_j|\le 4u/\sqrt{ju}\quad (j\ge2),\qquad
|N_j|\le1.07u/\sqrt{mj}.
\tag{5}
$$

For $N_j$, use (6) of [the mixed estimate](unequal.md). The projected difference is $-(2/(\pi x))\Im(\overline{Z_{2m}(x)}(L_j(x)-x T_m(x)/g_j^\ast))$. The bound follows from $1.05/x<1.07$. Neither (6) there nor the value estimate on $Z_{2m}$ requires a positive lower bound on $a$.

For $V_j$ the numerator after multiplication by $g_j^\ast$ is a sum of differences $P_{2j}(x)-P_{2h}(x)$ for $j\le h\le m$ with weights $4h+1$ for $h<m$ and $k$ at $h=m$. The weights sum to $g_j^\ast$. We have

$$
|P_{2h}-P_{2h-2}|\le 2u\min(1,1/\sqrt{hu}).
$$

Indeed the left side is $(4h-1)u^2|P_{2h-1}'|/(2h(2h-1))$. Use $u|P_{2h-1}'|\le2h-1$ by the transfer with norm at most 1. For $hu\ge1$, so $h\ge8$, the energy bound for the odd solution gives

$$
u^2 |P_{2h-1}'|\le
\frac{u\sqrt{(2h-1/2)^2+(1+x^2)/(4u^2)}}{\sqrt{\pi(h-1/2)u}}
\le 1.4\sqrt{hu}.
$$

This is more than sufficient. Thus $|V_j|$ is also bounded by $2iu/\sqrt{ju}$. The recurrence $V_{j-1}=(g_j^\ast/g_{j-1}^\ast)(V_j+P_{2j-2}-P_{2j})$ and $(4j-3)/g_{j-1}^\ast\le1/i$ give the stated difference estimate.

## 3. The short exchange sums

We give the constants because the same majorants enter at several points. From (2),

$$
S=\sum |R_i|d_j(v)\le 9.41(1+\log m)+4/v,
\quad S v/m<.023.
$$

Split at $i=m/2$ and use $d_j(v)\le1+.51/(iv)$ on the lower part, $d_j(v)\le1+1.002/b$ on the upper. Use $\sum_{i\ge1}1/i^2<1.65$. In this section, substituting $v=b/m$ makes the maxima used below immediate from $m\ge b\ge4096$, $u/v\le1/8$ and the decrease of $(1+\log m)/\sqrt m$.

The bound $|D_i(x)|\le1.07u/\sqrt{mi}+1/(2mj)$ from (5) gives

$$
\sum |R_i|d_j(v)|D_i(x)|\le
\frac{1.07u}{\sqrt m}\cdot4.7
\left(3+\frac{.51\cdot1.7}{v}+1.001\sqrt{2/m}(1+\log m)\right)
+\frac S{2m}<.053
$$

using $\sum i^{-3/2}\le3$ and $\sum i^{-5/2}\le1.7$. For the sum defining $\Delta$, the lower part $i\le m/2$ costs at most $.053\sqrt{2/(\pi b)}$ by (3). On $i>m/2$ use $|D_i|\le .7/m$, giving the bound

$$
|\Delta|\le.053\sqrt{2/(\pi b)}+
\frac{4.7\cdot1.001\cdot3\cdot.7}{\sqrt{\pi m b}}<.003.
\tag{6}
$$

At common zeros the exchange identity gives

$$
|W_m(x)-W_m(y)|\le
\frac{2\sum |R_iW_j(y)|+300|W_m(y)|}{2m-300}.
$$

Indeed insert $W_i(x)=V_i+\alpha_i W_m(x)$ and use the bound $|H(y)-2m|<300$ in [the exchange proof](exchange-determinant.md#positivity-of-the-denominator). Also

$$
\sum |R_iW_j(y)|
\le4.7(1+\log m+.85/v)\sqrt{2/(\pi b)}
+\frac{4.7\cdot1.001\cdot3}{\sqrt{\pi v}}.
$$

By (3) we obtain $v|W_m(x)-W_m(y)|<.003$, $v|W_m(x)|<.012$. Consequently

$$
\frac vm\sum |R_i|d_j(v)|W_i(x)|<.047.
\tag{7}
$$

Here the $V_i$ part uses $2Sv/m$, while $\sum|R_i|d_j(v)\alpha_i<17$ by $\alpha_i\le 2.01/(2j+1)$, splitting again at $i=m/2$.

The double sum in (1) is now small. For fixed $i$, as $l$ ranges from $i+1$ to $m-1$, $r$ ranges over $1\le r<j$. We have

$$
\sum_{r<j} A_r\sqrt{r/j}R(rv)|W_l(x)|\le78,\qquad
\sum_{r<j} A_r\sqrt{r/j}R(rv)|D_l(x)|\le39v/m.
$$

To verify the first use $\sum_{r<j} A_r\sqrt{r/j}\le15.2$ by (2), then $R(rv)|V_l|\le5$ and $R(rv)\alpha_l |W_m(x)|\le4.01r v (2.01/(2r+1))(.012/v)<.05$. For the second use (5) and first take $1/(2mr)$, giving at most $15.2\cdot4.01v/(2m)$. For the other part with $j\le m/2$, the cost is at most $15.2\cdot2.5\cdot1.07\sqrt 2 u/m$ as $l>m/2$. For $j>m/2$ take $\sum A_r\sqrt{r/l}\le9.6$ instead and obtain at most $9.6\cdot2.5\cdot1.07\sqrt 2 u/m$. Now apply (3) and the bounds through (7) to get

$$
|K|\le(.053\cdot78+.047\cdot39)/\sqrt{\pi b}<.053.
\tag{8}
$$

## 4. The long sum

At a common zero $\widetilde W_j=W_j(x)$ in (1). By substituting $V_j$ and $N_j$, the sum $AB+J$ becomes

$$
\begin{aligned}
&A H_m(y)+A\sum A_i V_j H_i(y)\\
&+ [A(W_m(x)-W_m(y))+\Delta W_m(y)]\sum A_i \alpha_j H_i(y)\\
&+2m\sum A_i N_j G_{im}(y)
+\frac{2m y}{k}\sum \frac{A_i c_i(y)}{g_j^\ast}.
\end{aligned}
\tag{9}
$$

The cancellation here uses $2m/g_j^\ast=(2m/k)\alpha_j$. The first term exceeds $.995$ by (6) and $H_m(y)=1-(\delta/z)p(y)$. The second line has magnitude at most

$$
(1.003\cdot.003+.003\cdot .009)\cdot 101/\sqrt b<.005
$$

by (3), (4) and the bound on the difference of the two $W_m$ values. The two terms on the third line cost at most

$$
\frac{2\cdot1.07\cdot1.01\cdot13.10 u}{v\sqrt{\pi b}}+
\frac{100}{\sqrt\pi b}<.046
$$

by (3)–(5) and $|c_i(y)|\le2\sqrt{iv}\thinspace R(iv)/(\sqrt\pi v^2)$.

To estimate the remaining sum on the first line, use

$$
\left|\sum A_i V_j H_i(y)\right|
\le\frac1{\sqrt{\pi b}}\left|\sum A_i V_j U_i(y)\right|.
$$

The constant part $U_i-T_i=1-C_i/z$ has a simple cancellation. In fact $A_i(1-C_i/z)=\gamma h_j$ with the $h_j$ from the exchange proof. Since $B_{-1}=0$ and $B_j-B_{j-1}=4j+1$, the sum including $j=0$ telescopes to

$$
\sum_{j=0}^{m-1}\frac{h_j}{g_j^\ast}
=\sum_{j=0}^{m-1}\left(\frac z{z-B_j}-\frac z{z-B_{j-1}}\right)
=z/k-1.
$$

Together with $\sum_{j=0}^{m-1} h_j W_j(x)=z(W_m(x)-p(x))$ this gives

$$
\gamma\sum_{j=0}^{m-1}h_j V_j=-\gamma z p(x)+\gamma k W_m(x).
$$

Here $V_0$ denotes the same subtraction as in (5), equal to $1- k W_m(x)/z$. Since $k|W_m(x)|\le kW_m(1)=z$, the full expression has magnitude at most $2\gamma z<6$. Subtracting the $j=0$ term costs at most $2\gamma h_0=2\delta/z$. Thus the constant part costs less than 6.01 before division by $\sqrt{\pi b}$.

For the $T_i(y)$ part use

$$
T_i(y)=\frac{2i(2i+1)}{4i+1}(Z_{2i+1}(y)-Z_{2i-1}(y)).
$$

The weights $p_i^\ast=A_i\cdot2i(2i+1)/(4i+1)$ are log-convex in the real interval $1\le i\le m-1$. To verify this choose $\epsilon>0$ with $C_{m+\epsilon}=z$, so $\epsilon<.001$. Up to constant factors these weights are

$$
\frac{(j+1/4)i(i+1/2)}
{(j+\epsilon)(m+i+1/2+\epsilon)(i-1/2+\epsilon)(2m-i+1+\epsilon)(i+1/4)}.
$$

In the second derivative of the logarithm the negative terms from the numerator are cancelled or exceeded, in order, by the first, third and fifth denominator terms. Thus the variation, including extension by zero at each end, is at most $2(p_1^\ast+p_{m-1}^\ast)<23$ by (1) in the tail proof.

In summation by parts the differences of $p_i^\ast$ multiply values bounded by $2.51\sqrt{u/v}$. Indeed $|V_j|\le\min(2,2iu)$ by (5), and $|Z_{2i\pm1}|\le \sqrt\pi/(2\sqrt{(i-1/2)v})$ by the odd-degree energy bound in [the mixed proof](unequal.md). For differences of $V_j$ pair $V_{j-1}-V_j$ with $p_i^\ast Z_{2i+1}$. This costs at most $4\cdot .887\cdot1.2\cdot9.6\sqrt{u/v}$ by (2), (5) and $p_i^\ast\le1.2 i A_i$. Consequently

$$
\left|\sum A_i V_j H_i(y)\right|\le
\frac{6.01+(23\cdot2.51+4\cdot .887\cdot1.2\cdot9.6)\sqrt{u/v}}{\sqrt{\pi b}}<.363.
$$

Finally $|E|<.165$. The first term in $E$ uses $|D_0(x)|<.05$ since

$$
|D_0(x)|\le 1/z+\frac{u^2}{x}\left(\log(2/u)+\frac{.887}{\sqrt a}\right),
$$

using the real second solution in the formula for $\xi_0$. The second term costs at most $18/\sqrt{\pi b}$ by the endpoint estimate of [the first tail proof](tail.md). Combining (8), (9) and the preceding bounds yields

$$
F>.995-1.003\cdot.363-.005-.046-.053-.165>0 .
$$

This contradicts (1) and proves the theorem.

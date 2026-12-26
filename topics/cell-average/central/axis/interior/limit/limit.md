# A limiting obstruction involving only two radial variables

Proof following [the localization argument](../corner.md), 26 December 2026. See the [independent review](../bessel-review/review.md). No Lean or Rocq proof.

Let $H_j=\sum_{i=1}^j1/i$ and $H_0=0$. For $a\ge0$ and $0<h\le1$ use

$$
\begin{aligned}
p_h(a)&=\sum_{j\ge0}\frac{(-a^2h^2)^j}{j!^2},&
f_h(a)&=\int_0^h 2l p_l(a)\thinspace dl,\\
Z_h(a)&=-p_h(a)\log h+\sum_{j\ge0} H_j\frac{(-a^2h^2)^j}{j!^2},&
T_h(a)&=h\partial_h Z_h(a),\qquad U_h(a)=T_h(a)+1-h^2 .
\end{aligned}
$$

Thus $p_h(a)=J_0(2ah)$ and $f_h(a)=h J_1(2ah)/a$ for $a>0$. Denote the profiles $h\mapsto f_h(a)$ and $h\mapsto U_h(a)$ by $f[a]$ and $U[a]$. The bilinear form

$$
I(F,G)=\int_0^1 \frac{F(h)}{1-h^2}
\left.\frac d{dt}\frac{G(t)}{1-t^2}\right|_{t=1-h}\thinspace dh
$$

is symmetric by integration by parts. The endpoint product vanishes since both profiles are $O(h^2(1+|\log h|))$ near zero with derivatives $O(h(1+|\log h|))$, and both are smooth at 1. Write $f(a)=f_1(a)$ and $T(a)=T_1(a)$.

**Proposition.** Suppose the deformation has triples for arbitrarily large $m$. There exist finite $a\ge b>0$ and $0<d\le d_\ast=(2/3-(4/9)\log 2)^{-1}$ such that

$$
\begin{aligned}
f(a)&=f(b)=c,\qquad c+d I(f[a],f[b])=0,\\
0&=T(a)T(b)+d\left[T(a)I(f[a],U[b])+T(b)I(U[a],f[b])
-c I(U[a],U[b])+c-1\right].
\end{aligned}
\tag{1}
$$

The obstruction is affine in the limiting deformation parameter. If $I(f[a],f[b])\ne0$, eliminate $d$ by $d=-c/I(f[a],f[b])$. Otherwise retain the possibility $c=0$. The subsequent [exclusion argument](../bessel/exclusion.md) rules out (1). Together the arguments give positivity for all sufficiently large $m$, with no explicit starting order yet.

## 1. Scaling

Use the notation in the localization proof for the finite objects. By that proposition pass to a subsequence on which $mu\to a$, $mv\to b$ with $a\ge b>0$ and $\delta\to d\ge0$. We may interchange coordinates in the common-zero and determinant tests. For fixed $\delta>0$ the last summand of the scalar equation for $\lambda$ tends to $1/\delta$. The others converge in sum to $\int_0^1 2/((1+t)^2(2-t))\thinspace dt=1/3+(4/9)\log 2$. Indeed take $i/m\to t\in(0,1)$ in $m r_i(M+\delta)$, uniformly on compact subintervals. The estimate in [the criterion](../../../criterion.md#2-two-scalar-bounds) gives a bounded majorant for all those rescaled summands. Monotonicity yields $\lambda-M\to d_\ast$.

Distinguish integer degrees $n$ of the finite Legendre solutions from their limiting indices $h=\lim n/(2m)$. In the second solution of the localization proof add $(\log a+\gamma_{\rm E})P_n$ at $x$ and $(\log b+\gamma_{\rm E})P_n$ at $y$, where $\gamma_{\rm E}$ is Euler's constant. Each shift changes the multiple of point evaluation subtracted in the divided difference. The determinant at a common zero is unchanged as in the proof of (3) there. The shift coefficients are constants under differentiation. This normalization leaves only $\log h$ in the limiting series.

For $n/(2m)\to h>0$ one obtains at $x$, and analogously at $y$,

$$
P_n(x)\to p_h(a),\quad
\frac{P_n'(x)}{2m^2}\to f_h(a),\quad
Z_n(x)\to Z_h(a),\quad T_n(x)\to T_h(a).
$$

Indeed with $w=(1-x)/2$, Rodrigues' formula gives

$$
P_n(x)=\sum_{r\le n}p_{nr}w^r,\qquad p_{nr}=(-1)^r\frac{(n+r)!}{(n-r)!\thinspace r!^2}.
$$

Before shifting, the second solution is

$$
Z_n(x)=P_n(x)\mathrm{arctanh}(x)-\sum_{r\le n}(H_n-H_r)p_{nr}w^r .
$$

The subtracted polynomial has value $H_n$ at 1 by the recurrence. Substitution into the Legendre equation in $w$ gives forcing $-\partial_w P_n$ for that polynomial. Its coefficient at order $r+1$ divided by $p_{n,r+1}$ equals the preceding ratio minus $1/(r+1)$. Now $w\sim a^2/(4m^2)$ and $\mathrm{arctanh}(x)-H_n+\log a+\gamma_{\rm E}\to-\log h$. For the derivative use $-(1-x^2)\partial_x=2w(1-w)\partial_w$, which gives $-1$ on $\mathrm{arctanh}(x)$. These limits hold term by term uniformly for $n/(2m)$ in compact subsets of $(0,1]$, by domination with a series of the form $\sum (1+r)^3 C^r/r!^2$. The formulas for $p_h,f_h$ also hold at $x=1$ by setting $a=0$.

## 2. Limiting row action

Undo the correction that introduced $e_m$. Row $m$ remains the pure term $c_m\otimes1$. For $i<m$ and $j=m-i$ the row applied to an array $V_l$ is

$$
\alpha_i\left(V_j+\frac{\sum_{l=0}^j w_l V_l}{z-B_j}\right).
\tag{2}
$$

For $h=i/m$ in compact subintervals of $(0,1)$, $t=1-h$, the limit of $m$ times (2) acting on an array with limiting values $V(l/m)$ is

$$
\frac{d}{1-h^2}\thinspace \partial_t\left(\frac{\int_0^t 2l V(l)\thinspace dl}{1-t^2}\right).
\tag{3}
$$

Indeed $m\alpha_i\to2dt/((1-h^2)(1-t^2))$. First take $V_l=P_{2l}(y)$, giving $V(t)=p_t(b)$. Thus $q(x,y)/(2m^2)\to f(a)+d I(f[a],f[b])$. Exchanging $a,b$ gives the first line of (1). At the endpoint $q(1,x)/(2m^2)-q(x,1)/(2m^2)\to1-f(a)$ by the same symmetry.

For the determinant the scaled first-variable entry $c_i/(2m^2)$ tends to $f_h$ and its divided-difference entry $U_i$ tends to $U_h$. The second-variable entry $e_l$ tends to $p_t$ and its divided-difference entry $2m^2 K_l$ tends to $-2a^2 Z_t(a)-1$ for $t=l/m>0$. The integral of this last function with weight $2t$ from 0 to $h$ is $U_h(a)$, since $T_h'=-4a^2 h Z_h$. We may set $2m^2 K_0$ to zero when taking the limit. In the pure row of the negative term with $k=m$, the exact common-zero cancellation leaves $-K_0(1-M/z)q(x,1)\to0$. In (2) it has vanishing contribution.

The paired entry $D_{kj}(y)$ in (3) of the localization proof tends for $h=k/m$, $t=j/m$ to

$$
D_b(h,t)=
\begin{cases}
T_h(b)p_t(b)+1-h^2,& t\le h,\\
-2b^2 f_h(b) Z_t(b)-h^2,&t>h.
\end{cases}
$$

The two expressions coincide on the diagonal by the Wronskian. The integrated pair is particularly simple.

$$
\mathcal B_b(f_h,f_t):=\int_0^t 2l D_b(h,l)\thinspace dl
=f_{\min(h,t)}(b)T_{\max(h,t)}(b)
+\min(h,t)^2(1-\max(h,t)^2).
\tag{4}
$$

For $t\le h$ integrate the first branch. For $t>h$ use $T_t'=-4b^2 t Z_t$ on the second branch to get the displayed symmetric expression. We also use $\mathcal B_b(f_h,1)=U_h(b)$, obtained by $t=0$ in the unintegrated pair. In particular $\mathcal B_b(f_1,p_t)=T(b)p_t(b)$ and $\mathcal B_b(f_1,f_t)=T(b) f_t(b)$.

Here are domination details for both applications of (3). The positive mass in (2) is at most $C m/i^2$ by (1) in the localization proof. For the first index $i$, $|U_i(x)|+|c_i(x)|/(2m^2)\lesssim(i/m)^{3/2}$, and for $k$, $|D_{kj}(y)|\lesssim(k/m)^{3/2}$ uniformly in $j$. These estimates follow from (4) and (5) there and remain valid under the fixed shifts, by $|P_n'|\le n(n+1)/2$. Thus each row costs at most $C m^{-1}(i/m)^{-1/2}$ before the $K$ factor. The entry $|2m^2 K_l|$ is bounded by $C\sqrt{m/(l+1)}$ by (4) and the explicit $l=0$ formula. At $j=m-i$ the average of this last majorant over $0\le l\le j$ with weights $w_l$ is bounded by $C'\sqrt{m/(j+1)}$ by summing $\sqrt{l+1}$. This gives an extra $(1-i/m)^{-1/2}$ on the row carrying $K$. The resulting powers bound the end sums by $O(\sqrt\epsilon)$ when omitting endpoint intervals of relative length $\epsilon$. On middle rows the part $l<\epsilon m$ in the weighted average vanishes uniformly as $\epsilon\downarrow0$ by the same summation. Hence the compact Riemann sums converge and the resulting integrals are absolutely convergent.

## 3. Cancellation of the term quadratic in $d$

To describe both applications of (3) write

$$
F_h=\frac{f_h}{1-h^2},\qquad
\mathcal M=\int_0^1 F_h\otimes F_{1-h}'\thinspace dh ,
$$

where the prime denotes differentiation in the subscript before substituting $1-h$. The limiting array in the determinant is $f_1\otimes 1+d\mathcal M$. For two pure entries $r\otimes s$ and $g\otimes l$, their ordered pairing in the limiting sum is

$$
\big[\mathcal U_a(r)\thinspace l(a)-r(a)\thinspace \mathcal U_a(l)\big]\mathcal B_b(g,s).
\tag{5}
$$

Here $\mathcal U_a(f_h)=U_h(a)$ and $\mathcal U_a(1)=0$ as allowed above. Differentiate with respect to the indices and apply scalar factors to extend these assignments inside the integrals. This notation records (3) applied to the $e_l$ and $K_l$ columns and (4) applied to $D_{kj}$. Only the displayed pairings are needed.

The contribution with both entries from $\mathcal M$ is zero. To see this truncate the two row parameters $h,r$ to $[\epsilon,1-\epsilon]$. Integrate by parts in the second row parameter $r$ to switch $F_r\otimes F_{1-r}'$ to $F_r'\otimes F_{1-r}$ plus boundary terms. Under $r\mapsto 1-r$ the bracket in (5) is now antisymmetric in $h,r$, and the mixed derivative of (4) with the denominator factors is symmetric off the diagonal. Formula (4) is continuously differentiable across the diagonal by the matching branches of $D_b$. There is no jump term. Thus the integral remaining after integration by parts is exactly zero on the truncated square.

For the endpoint terms put $t=1-h$ and $L(h)=1+|\log h|$. Let $A(h,r)=X(h)Y(1-r)-Y(h)X(1-r)$ with $X(h)=U_h(a)/(1-h^2)$ and $Y(h)=f_h(a)/(1-h^2)$. The original bracket equals $-\partial_r A$. Its antiderivative in the boundary term, up to sign, is $A$. This is the quantity needed after integration by parts. It has absolute value bounded by $C h^2 L(h)(1-r)^2 L(1-r)/((1-h)r)$. The factor from the paired entries is bounded by

$$
\left|\partial_t\frac{\mathcal B_b(f_r,f_t)}{(1-r^2)(1-t^2)}\right|
\le C\frac{r^2 t(L(r)+L(t))}{(1-r)(1-t)^2}.
$$

Indeed (4) gives, with $m_0=\min(r,t)$ and $M_0=\max(r,t)$,

$$
\mathcal B_b(f_r,f_t)
=(f_{m_0}(b)-m_0^2) T_{M_0}(b)+m_0^2 U_{M_0}(b).
$$

Use $f_h(b)-h^2=O(h^4)$ with derivative $O(h^3)$, $U_h(b)=O(h^2 L(h))$ with derivative $O(hL(h))$, and boundedness of $T_h(b)$. This proves the estimate on either side of the diagonal. The integral in $h$ of the product of the two bounds is $O(r(1-r)L(r)L(1-r))$ because only integrable logarithms remain in $h$. Hence both endpoint terms tend to zero. The original integral converges absolutely as proved above.

The pure row paired with itself gives $T(a)T(b)$. With the pure row second, (5) gives $T(b) I(U[a],f[b])$. With the pure row first it gives $T(a) I(f[a],U[b])-f(a) I(U[a],U[b])$. The explicit endpoint correction in (3) of the localization proof tends to $d(f(a)-1)$. Combining the terms proves the second line of (1). If $d=0$, both $f(a)$ and $f(b)$ vanish, forcing $T(a)T(b)\ne0$ by the two Wronskians. Thus $d>0$, as claimed.

This reduction has an analytic proof with no dependence on floating-point evaluations.

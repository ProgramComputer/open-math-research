# Anisotropic weights at large odd half-degree

Partial theorem for [Cui, Ding and Wu, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). Agent-assisted work, [independent agent-assisted review](review/review.md) passed after corrections. No Lean or Rocq verification.

**Theorem 1.** Let $0\le T<1$. For all sufficiently large odd $n=2m-1$, the [continuation construction](../path.md) gives a positive cubature through degree $2n+1$ with $n(n+1)$ distinct interior points for every $0\le t\le T$. In particular the conjecture holds on total degrees $2n,2n+1$ in the range $|\theta|\ge(1-T)/(1+T)$.

The threshold can depend on $T$ and this argument gives no effective value. The [companion argument](../odd-close/near.md) handles sequences with $t\to1$. The equal-weight case has a [separate deformation](../deformation.md).

The two polynomials defining the rule look different. After scaling near a corner, both acquire the same integral correction. Their pure terms become the derivative profile $f$ in the first variable and a weighted combination $G_t$ of derivative and value in the second. We first show that a possible loss of positivity must occur on this scale. Then we calculate its limiting determinant. The [radial argument](radial.md) rules out the resulting system.

## 1. Rows of the kernels

Use the notation of the [continuation proof](../path.md), with $\alpha=1/z$, $\beta=t/z$ in place of its $a,b$. Write $R$ for the product reproducer of parity odd-even and $R'$ for the one of parity even-odd. Thus its two polynomials at $0<t<1$ are

$$
q=\alpha\beta R,\qquad
B=\lambda' F_{2m}(\beta,y)+\alpha\beta\thinspace  yR',
\qquad \lambda'=1-\alpha\beta R'(1,1).
$$

The kernel formula for $q$ follows by testing the maximizing equation in its parity, since $q(1,1)=1$. We analyze any sequence of triples $q=B=W=0$ with $m\to\infty$ and $0<t\le T$. We take a subsequence on which $t$ converges and use $t$ also for its limit when no confusion is possible. Reflect the common zero into $0\le x,y<1$. The determinant changes at most by sign. Put

$$
u=\sqrt{1-x^2},\quad v=\sqrt{1-y^2},\quad
a=mu,\quad b=mv,\quad N_0=2m^2.
$$

Write $c_i=P_{2i}'$, $e_j=P_{2j}$, $C_i=i(2i+1)$, $B_j=(j+1)(2j+1)$, $M=C_m$, $N=B_{m-1}$, $w_j=4j+1$. Here $P_j$ is Legendre with $P_j(1)=1$. We have $0<z-M<4$ by monotonicity in $t$ and the [isotropic bound](../criterion.md#2-two-scalar-bounds). Define the pure coefficient and rescaled polynomials by

$$
\lambda=\frac{t M}{(z-M)(z-t)},\qquad
Q=\frac{N_0}{\lambda}q,\qquad
G=\frac{N_0}{\lambda'} B .
$$

The first polynomial has a pure term $(N_0/M)c_m(X)$. The second has $N_0 F_{2m}(\beta,Y)$. All other terms are rows

$$
\begin{aligned}
Q_{\rm mix}&=\sum_{i=1}^{m-1} c_i(X)\sum_l A_{il}e_l(Y),\\
G_{\rm mix}&=\sum_{k=1}^{m} Yc_k(Y)\sum_l E_{kl}e_l(X).
\end{aligned}
$$

Here is a common row formula with index $i$, complement $j=m-i$, weights $(r,s)$ and normalization $\nu$. On an array $V$ the row acts by

$$
\mathcal R_i(V)=\rho_i
\left(V_j+\frac{s\sum_{l=0}^j w_l V_l}{z-sB_j}\right),\qquad
\rho_i=\frac{N_0 t w_j}{\nu(z-rC_i)(z-sB_{j-1})}.
\tag{1}
$$

Use $(r,s,\nu)=(1,t,\lambda)$ for $A$ and $(t,1,\lambda')$ for $E$. The identity follows by expanding the product reproducer in increments of the even endpoint kernel in its second factor. Indeed that kernel through degree $2j$ is $\sum_{l\le j}w_l e_l/(1-sB_j/z)$ and consecutive subtraction gives (1). The omitted row $i=m$ of $A$ gives the stated pure term.

**Lemma 2.** Along the sequence,

$$
\lambda,\lambda'\longrightarrow \Lambda(t)
=1-t\int_0^1\frac{2h}{(1+h)^2(1-t(1-h)^2)}\thinspace dh
\ge \frac23-\frac49\log 2>.358 .
\tag{2}
$$

Indeed first use (1) without normalization, setting $\nu=1$. Uniformly the $A$ rows have mass $O_T(1/m)$ and the $E$ rows have mass $O_T(m/i^2)$. For $A$, use $z-C_i\ge 2jm$ and $z-t B_j\gtrsim_T m^2$. For $E$, use $z-t C_i\gtrsim_T m^2$, $z-B_j\ge im$. Evaluating a row at the corner multiplies its mass by $C_i/N_0\lesssim(i/m)^2$. Thus both endpoint sums admit Riemann limits. If $h=i/m$ and $l=1-h$, then, away from the ends, the row limit on continuous data is

$$
m\mathcal R_i(V)\ \longrightarrow
\frac{t/\nu}{1-rh^2}
\left(\frac{\int_0^l 2p V(p)\thinspace dp}{1-s l^2}\right)'.
\tag{3}
$$

The prime acts on $l$ before substitution. At the corner use $V=1$ and multiply by $h^2$. Integration by parts interchanges $(r,s)$ because the product of $h^2/(1-rh^2)$ and $l^2/(1-s l^2)$ vanishes at both ends. In either order the result is the integral subtracted in (2), including its factor $t$. The pure $q$ term accounted for $\lambda$, while the endpoint of $\alpha\beta R'$ equals $1-\lambda'$. This proves the two limits. Setting $t=1$ in the increasing subtracted term gives the lower bound by elementary integration.

Both $a,b$ are bounded below by a positive constant. For $b$ use the lower bound on $B(x,1)$ in [Lemma 2 of the continuation proof](../path.md#3-the-two-remaining-sides). For $a$, expand $q(1,y)$ instead by increments of the odd kernel in $x$. Its last increment multiplies a constant in $y$. Its coefficient differs from $\lambda$ by $O(1/m)$, the preceding endpoint kernel $C_{m-1}/(1-C_{m-1}/z)$ times $\alpha\beta/(1-\beta)$. Every other summand is a positive multiple of $\sum_{l\le j}w_l e_l(y)$, at least $-B_j/4$ by the [five-vector bound](../criterion.md#3-geometry-and-quotient). Hence $q(1,y)$ is bounded below by a positive constant since the last proportion exceeds $1/5$ by (2). Both polynomials have nonnegative product Legendre coefficients summing to one, by the kernel increments and $F_{2m}=(1-\beta N)P_{2m}+\beta P_{2m-1}'=(1-\beta M)P_{2m}+\beta y c_m(y)$. Thus their first derivatives on the square are $O(m^2)$, which proves the claim.

## 2. Divided differences and localization

We use the unscaled Legendre solutions $Z_j,T_j$, bounds and recurrence from [the corner argument](../axis/interior/corner.md#2-a-two-variable-determinant). Put

$$
\begin{aligned}
U_i&=T_{2i}(x)+1-\alpha C_i,&
K_l&=-u^2 Z_{2l}(x)-x\alpha,\\
\mathcal D_{kj}&=
\begin{cases}
T_{2k}(y)e_j(y)+1-\beta C_k,&j\le k,\\
-v^2 c_k(y) Z_{2j}(y)-\beta C_k,&j>k.
\end{cases}
\end{aligned}
$$

Here $j,l<m$. Extend $A$ by $A_{m0}=N_0/M$, its only entry on row $m$. The pure $G$ row has divided difference

$$
H_m=N_0\big[-(1-\beta M)v^2 Z_{2m}(y)+\beta y T_{2m}(y)\big].
$$

At a triple the determinant equation becomes

$$
\begin{aligned}
0={}& H_m\sum_{i,j}A_{ij} U_i e_j(y)\\
&+ y\sum_{i,j,k,l} A_{ij} E_{kl}
[U_i e_l(x)-c_i(x)K_l]\mathcal D_{kj}\\
&-\alpha\beta y[Q(1,1)G(x,1)-xG(1,1)Q(x,1)] .
\tag{4}
\end{aligned}
$$

To see this, multiply the determinant for $Q,G$ by $u^2v^2$. In the product part subtract the multiples $u^2 Z_0(x)+x\alpha$ and $v^2 Z_0(y)+y\beta$ of point evaluation from the scaled divided differences, as in [equation (3) of the corner proof](../axis/interior/corner.md#2-a-two-variable-determinant). In the first coordinate they cancel by antisymmetry and in the second by the two equations at the node. That calculation gives $U_i,K_l,\mathcal D_{kj}$. The entry for $Yc_k e_j$ is $y\mathcal D_{kj}$ since the difference integrates the odd polynomial $c_k e_j$. For $F_{2m}e_j$, orthogonality against $\Delta_y e_j$ gives $H_m e_j(y)$ after scaling, using $F_{2m}=(1-\beta M)P_{2m}+\beta Yc_m$. Indeed the two coordinate contributions are $(1-\beta M)(-v^2Z_{2m}(y)-y\beta)$ and $\beta y(T_{2m}(y)+1-\beta M)$, whose endpoint terms cancel. Thus the term containing $K_0$ in the pure row is exactly zero by $Q(x,y)=0$. For the endpoint part, at $X,Y=\pm1$ use $u^2/(X-x)=X+x$, $v^2/(Y-y)=Y+y$. Odd-even parity of $Q$ and even-even parity of $G$ give the last line of (4).

**Lemma 3.** Both radii remain bounded.

Suppose $\max(a,b)\to\infty$, passing to subsequences so each radius has a limit in the extended half-line. Constants below may depend on $T$ and the positive lower bound for $a,b$. By the [Legendre bounds](../axis/interior/corner.md#3-bounds-and-oscillation),

$$
|U_i|+u^2 |c_i(x)|\lesssim\sqrt{iu},\qquad
v^2|c_k(y)|+|\mathcal D_{kj}|
\lesssim \min((kv)^{3/2},\sqrt{kv}).
\tag{5}
$$

The change of endpoint weight in $\mathcal D$ preserves the estimate since $C_k/z=O((k/m)^2)$. The mixed $A$ rows acting on $e_j(y)$ contribute $o(\sqrt a)$ with either $U_i$ or $u^2 c_i(x)$. If $b\to\infty$, their mass $O(1/m)$ per row and $|e_j(y)|\lesssim((j+1)v)^{-1/2}$ give $O(\sqrt{a/b})$. Indeed the weighted average of this bound up to $j$ with weights $w_l$ satisfies the same bound. If $b$ is bounded, apply the [rotating-vector summation in the proof of (9)](../axis/interior/corner.md#3-bounds-and-oscillation) in $i$. To spell out the variation required there, omit the first and last $\epsilon m$ indices at cost $O(\epsilon\sqrt a)$. On the middle interval $\rho_i=O_\epsilon(1/m)$ with differences $O_\epsilon(1/m^2)$. The bracket in (1) is bounded with differences $O_\epsilon(1/m)$ by the Legendre transfer at $v=O(1/m)$ and the change of one summand. The partial sums of $T_{2i}(x)/\sqrt a$ and $u^2 c_i(x)/\sqrt a$ there are $O_\epsilon(1/u)$. The additive shift in $U_i$ costs $O(1)$ before division by $\sqrt a$. Summation by parts gives the claim.

Consequently $Q(x,y)=0$ gives $u^2 c_m(x)=o(\sqrt a)$. The Wronskian
$P_{2m}(x) T_{2m}(x)=-1-u^2 c_m(x)Z_{2m}(x)$
then implies $|T_{2m}(x)|\gtrsim\sqrt a$. This also holds when $a$ stays bounded, as $Z_{2m}(x)=O(1/\sqrt a)$. The sum multiplying $H_m$ in (4) therefore has magnitude at least a positive multiple of $\sqrt a$.

For the reverse rows we need, uniformly in $j<m$,

$$
\begin{aligned}
&\sum_{k=1}^m
(v^2 |c_k(y)|+|\mathcal D_{kj}|)
\left(\left|\sum_l E_{kl}e_l(x)\right|
+u^{-2}\left|\sum_l E_{kl} K_l\right|\right)\\
&\hspace{16mm}\lesssim
\sqrt b\thinspace \frac{1+\log(2+a)}{\sqrt a}
+\frac{b}{a^{3/2}}
=o(b^{3/2}).
\tag{6}
\end{aligned}
$$

Here the uncorrected row masses near $k=1$ would be too large. For $k<m$, write $j_0=m-k$, replace the sum in (1) by the full sum through $m-1$ minus its tail, and isolate the full sum as the exceptional element $e_m=P_{2m-1}'/(2m)$. The ordinary row has leading coefficient $\rho_k=O(1/k)$, total variation at most $2\rho_k$ and sum on a constant $\rho_k(z-N)/(z-B_{j_0})=O(1/k^2)$. The exceptional coefficient is $2m\rho_k/(z-B_{j_0})=O(1/k^2)$. The [ordinary row bound (7)](../axis/interior/corner.md#3-bounds-and-oscillation) thus applies. Indeed the ordinary entries have indices $l\ge m-k$. For $k\ge m/2$ sum the value bounds $O(((m-k)u)^{-1/2}+1/a^2)$ against $O(1/m)$. For $k<m/2$, subtract the value at $m-k$ to exploit the row sum and use neighboring changes $O(u/\sqrt a)$ to get
$O((k^{-2}+k^{-1}\min(1,ku))/\sqrt a)$ per row. These estimates include $K_l/u^2$. The exceptional element and its divided difference divided by $u^2$ are $O(1/(u\sqrt a))$ by [bound (5) there](../axis/interior/corner.md#3-bounds-and-oscillation). By (5) here the sum against exceptional coefficients is $O(v)$, giving the second term of (6). Finally $k=m$ contributes only $O(\sqrt b(1+\log(2m))/m^2)$ since the sole coefficient is $O(1/m^2)$ and $K_0/u^2=O(1+\log(2m))$. This proves (6).

At a common zero, (6) implies $v^2 N_0 F_{2m}(\beta,y)=o(b^{3/2})$. If $b\to\infty$, then $v^2\beta N_0 y c_m(y)=O(\sqrt b)$, so $P_{2m}(y)=o(1/\sqrt b)$ since $1-\beta M\ge1-T$. The Wronskian forces $|Z_{2m}(y)|\gtrsim1/\sqrt b$ and hence $|H_m|\gtrsim b^{3/2}$. If $b$ tends to a positive finite value, the first and second solutions in the [radial limit](../axis/interior/limit/limit.md#1-scaling) give $G_t(b)=0$ and $H_m\to H_t(b)$ with the shifted solutions of Section 3. The permissible shift changes the limit by a multiple of $G_t(b)$ and $H_t(b)\ne0$ by the Wronskian. Thus the same lower bound holds.

The pure term in (4) is now bounded below in magnitude by a positive multiple of $\sqrt a\thinspace  b^{3/2}$. The mixed term is $o(\sqrt a\thinspace  b^{3/2})$ by (5), (6) and bounded total mass of $A$. The endpoint part is $O(1)$ by nonnegative Legendre coefficients and (2). This contradiction proves Lemma 3.

## 3. The common radial correction

Pass to finite positive limits $a,b$. Write $p_h(x)=J_0(2xh)$, $f_h(x)=\int_0^h 2l p_l(x)\thinspace dl$, $p=p_1$, $f=f_1$. Use the complex wave $D$ of [the isotropic exclusion](../axis/interior/bessel/exclusion.md#1-the-wave) throughout. Define

$$
G_s(x)=s f(x)+(1-s)p(x),\qquad
H_s(x)=s D(x)+(1-s)xD'(x)/2,\qquad
U_{s,h}(x)=D(xh)+1-sh^2 .
$$

We use subscripts $s\in[0,1]$ on continuous functions, distinct from the finite-order divided difference $H_m$. In particular $\Im H_s(x)=\kappa x^2G_s(x)$, where $\kappa$ is the positive constant in the wave. The nonzero Wronskian $\Im(\overline D D')=-2\kappa x$ gives $H_s(x)\ne0$ for $x>0$.

For profiles $F,G$ set

$$
I_t(F,G)=\int_0^1
\frac{F(h)}{1-h^2}
\left(\frac{G(l)}{1-tl^2}\right)'_{l=1-h}\thinspace dh .
$$

Every occurrence below has profiles of size $O(h^2(1+|\log h|))$ at zero with derivative $O(h(1+|\log h|))$, smooth at one. Hence the integrals converge absolutely and integration by parts exchanges the two profiles together with their denominators. We abbreviate the profiles at $a,b$ by $f_a,f_b,U_a,U_b$, using weights $1,t$ for $U_a,U_b$. Put $d=t/\Lambda(t)$.

**Lemma 4.** A sequence of triples as above implies

$$
\begin{aligned}
&f(a)=G_t(b)=c,\qquad c+d I_t(f_a,f_b)=0,\\
&0=D(a) H_t(b)+d\big[
H_t(b) I_t(U_a,f_b)+D(a) I_t(f_a,U_b)
-c I_t(U_a,U_b)+c-1\big].
\tag{7}
\end{aligned}
$$

*Proof.* The [Legendre scaling proof](../axis/interior/limit/limit.md#1-scaling) allows adding any constant multiple of the first solution in each variable. At both coordinates add $(\gamma_{\rm E}-g-i\kappa/2)P_j$ to the unshifted finite $Z_j$, where $g$ is the decimal wave constant. This gives, at $x$ with $j/(2m)\to h>0$,

$$
P_j\to p_h(a),\quad
P_j'/N_0\to f_h(a),\quad
T_j\to D(ah),\quad
Z_j\to -D'(ah)/(4ah).
$$

Indeed the logarithmic coefficient in the second series is now $-\log(ah)-g-i\kappa/2$. At $y$ use $b$ in place of $a$. In particular $F_{2m}(\beta,y)\to G_t(b)$ and $H_m\to H_t(b)$ by the two displayed components of the finite divided difference.

For the mixed polynomials divided by $N_0$, (3) at $V(p)=p_p(b)$ and its reverse at $a$ give exactly $d I_t(f_a,f_b)$ in both orders. This proves the first line. At an endpoint the same calculation applies to the first solutions with argument zero. Thus $G(x,1)/N_0-Q(x,1)/N_0\to1-f(a)$, giving the term $d(c-1)$ from the last line of (4).

For the first line of (4), the scaled row with $U_i$ has limit $D(a)+d I_t(U_a,f_b)$. For the second line, the integral of the limiting $N_0 K_l$ with weight $2p$ from $p=0$ to $p=h$ equals $U_{1,h}(a)$ by the series or the differential equation. The value of $\mathcal D_{kj}$ at $j=0$ tends to $U_{t,h}(b)$ for $k/m\to h$. Thus the pure row of $Q$ paired with mixed $G$ gives $d[D(a)I_t(f_a,U_b)-c I_t(U_a,U_b)]$.

We give the cancellation for the remaining quadratic term. For $k/m\to p$ integrate the limiting $\mathcal D_{kj}$ against the weight $2j/m$ in $j/m$ from zero to $l$. The result is

$$
\mathcal B(p,l)=f_{\min(p,l)}(b) D(b\max(p,l))
+\min(p,l)^2(1-t\max(p,l)^2).
$$

This is [the isotropic identity (4)](../axis/interior/limit/limit.md#2-limiting-row-action) with the extra term $(1-t)p^2l^2$, since changing the weight adds $(1-t)p^2$ in both branches. The shift of the second solution adds a multiple of $f_p(b)f_l(b)$. The branches therefore still match with continuous first derivatives.

Put $X(h)=U_{1,h}(a)/(1-h^2)$, $Y(h)=f_h(a)/(1-h^2)$ and
$A(h,p)=X(h)Y(1-p)-Y(h)X(1-p)$. Formula (3) twice gives the quadratic term divided by $d^2$ as

$$
-\iint_{(0,1)^2}
\partial_p A(h,p)
\left.\partial_l\frac{\mathcal B(p,l)}{(1-tp^2)(1-tl^2)}\right|_{l=1-h}
\thinspace dh\thinspace dp .
$$

For $d=0$ omit the term directly. On the square $[\epsilon,1-\epsilon]^2$ integrate by parts in $p$. Substitution $p\mapsto1-p$ leaves the mixed derivative symmetric in the two integration variables and the undifferentiated $A$ antisymmetric. The integral is zero. To justify removal of the ends, put $L(h)=1+|\log h|$. Then

$$
|A(h,p)|\lesssim\frac{h^2(1-p)^2 L(h)L(1-p)}{(1-h)p},\qquad
\left|\partial_l\frac{\mathcal B(p,l)}{(1-tp^2)(1-tl^2)}\right|
\lesssim_T p^2 l\thinspace (L(p)+L(l)).
$$

For the second bound write $i=\min(p,l)$, $j=\max(p,l)$ and
$\mathcal B=(f_i(b)-i^2)D(bj)+i^2 U_{t,j}(b)$, using $f_i(b)-i^2=O(i^4)$ with derivative $O(i^3)$. The two denominators are bounded below as $t\le T<1$. The product integrated in $h$ tends to zero as $p\to0,1$, since $l=1-h$ cancels the indicated pole. There is no jump contribution on the diagonal.

Finally, all the row limits used in this argument admit the [same domination as the isotropic calculation](../axis/interior/limit/limit.md#2-limiting-row-action). In detail, the absolute uncorrected mass from (1) is at most $C_T m/i^2$ in either order. For $c_i/N_0,U_i$ and $\mathcal D_{ij}$ the size is $O((i/m)^{3/2})$ on the bounded radial scale. This follows from (5) with the stronger small-index estimate of [the Legendre bounds](../axis/interior/corner.md#3-bounds-and-oscillation) and remains true under the fixed complex shift. For $N_0 K_l$ the bound is $C\sqrt{m/(l+1)}$, including $l=0$ since the value there is $O(1+\log m)$. The weighted average in (1) obeys the same bound with $j$ in place of $l$. Thus each row costs $O(m^{-1}(i/m)^{-1/2})$ with at most the extra factor $\sqrt{m/(m-i+1)}$ on the reverse row. These bounds give $O(\sqrt\epsilon)$ on both end sums and the weights $w_l$ make the small $l$ tail negligible on middle rows. This justifies the limits, absolute integrability and the cancellation. The pure $G$ row was already simplified in (4). This proves (7). $\square$

By the [radial exclusion](radial.md), system (7) has no solution. If triples existed for unbounded odd orders on $0<t\le T$, the preceding subsequence would give one. Hence for all sufficiently large odd orders there are no triples on this parameter interval. The continuation argument then gives positive simple interior rules through $T$ itself, since there is no obstruction there either. Reflection invariance supplies the odd test degree. This proves Theorem 1.

## 4. Optional rational checks

The proof of (4) uses the exact identity
$F_{2m}=(1-\beta N)P_{2m}+\beta P_{2m-1}'=(1-\beta M)P_{2m}+\beta YP_{2m}'$. The different constants arise because $YP_{2m}'=P_{2m-1}'+2mP_{2m}$. The [rational checker](finite.py) tests both versions against the definition, tests both kernel expansions by integrating all monomials of the relevant parity, and compares (4) against direct monomial integration. It uses rational $z$ and then adjusts one coefficient of each polynomial to force a common rational zero for the determinant test. This is valid for testing (4) since the transfer calculation only requires the row structure and the common zero. These are identity checks, with no implication about the true spectral root.

With Python 3.10 or newer, assertions enabled, run

~~~sh
python3 -B finite.py
~~~

The expected line is `PASS 15 rational row and determinant tests`. For the verification needed in the proof, see [the radial certificate](certificate.md#4-reproduction).

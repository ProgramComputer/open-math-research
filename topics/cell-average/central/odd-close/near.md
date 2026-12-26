# Odd half degrees as the weights approach equality

Proof for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). No Lean or Rocq claim. [Independent agent-assisted review](review/review.md) passed after a correction to (8).

**Proposition.** In the [continuation](../path.md) for odd $n=2m-1$, no sequence of triples $q=B=W=0$ has $m\to\infty$ and $0<t<1$ tending to one.

This is the regime missing from the [fixed anisotropy argument](../aniso-odd/odd.md). The gap of the second kernel may now be arbitrarily small. Normalizing by that gap is poorly conditioned. Instead combine its top row with the auxiliary Legendre term. This gives a single nonvanishing pair of waves, even when the two directional weights converge to equality at an arbitrary rate. A weighted version of the [corner proof](../axis/interior/corner.md) handles the remaining rows.

## 1. Joining the two top terms

Retain the indices $C_i=i(2i+1)$, $B_j=(j+1)(2j+1)$, $M=C_m$, $N=B_{m-1}$, $w_j=4j+1$ from the fixed anisotropy proof. Write $\alpha=1/z$, $\beta=t/z$, $\delta=z-M$, $d=z-tM$, $c_i=P_{2i}'$ and $e_j=P_{2j}$ for $j<m$. On the putative sequence let

$$
\Lambda=\frac23-\frac49\log 2,\quad
H=t\lambda'+\frac{tz}{d(z-1)},\quad L=\frac{d\lambda'}{H},
$$

where $\lambda'=1-\alpha\beta R'(1,1)>0$ from [the construction](../path.md). Then

$$
\delta\to1/\Lambda,\qquad H\to\Lambda,\qquad
0\le L=O(d),\qquad d-tL=O(1),\qquad d=o(m^2).
\tag{1}
$$

Indeed $0<\delta<4$ by the isotropic bound and monotonicity, so the last estimate holds. In each of $\alpha\beta R(1,1)$ and $\alpha\beta R'(1,1)$ the endpoint sum from indices $1\le i<m$ tends to $1-\Lambda$ by [the row limit](../aniso-odd/odd.md#1-rows-of-the-kernels) at $t=1$ with unit normalization. The row mass before multiplication by $C_i/(2m^2)$ is bounded by $K m/i^2$ in either order, since $z-C_i\gtrsim m(m-i)$, $z-B_{m-i}\gtrsim mi$. This gives a uniform bound $K/m$ after multiplication, including when $t\to1$. The remaining pure contributions are $tM/(\delta(z-t))$ and $tM/(d(z-1))$, respectively. The first tends to $\Lambda$ since $q(1,1)=1$. The second plus $\lambda'$ tends to $\Lambda$. This proves the first two limits. The identity $d-tL=tz/((z-1)H)$ gives the rest.

Scale the first polynomial by $\delta(z-t)/t$ and the second by $z/H$. The pure parts are now $c_m(x)$ and

$$
y c_m(y)+L P_{2m}(y)
$$

since $zF_{2m}(\beta,y)=t y c_m(y)+dP_{2m}(y)$. Reflect the point to $0\le x,y<1$. It has $y>0$ because the second polynomial at zero in this variable is $L P_{2m}(0)\ne0$. In evaluating at this point we divide the second polynomial by $y$. This is a scalar normalization of tests at the point. We do not use polynomial exactness on a rational function.

We can order the two coordinates either way. Denote them now by $x,y$ in the chosen order and carry along their parameters

$$
(r_x,d_x,L_x),(r_y,d_y,L_y)
=(1,\delta,0),(t,d,L)
$$

in the corresponding order. A quotient $L_x/x$ or $L_y/y$ with vanishing numerator means zero even at zero. Put $u=\sqrt{1-x^2},v=\sqrt{1-y^2},a=mu,b=mv$. Both radii are bounded below. For the coordinate originally first, the lower bound on the vertical side in [the fixed anisotropy proof](../aniso-odd/odd.md#1-rows-of-the-kernels) applies since the top proportion tends to $\Lambda>1/5$. For the other coordinate use [the horizontal side bound](../path.md#3-the-two-remaining-sides). In both cases use the $O(m^2)$ derivative bounds there.

## 2. Two independent row arrays

Keep $e_m=P_{2m-1}'/(2m)$ as an exceptional column, a linear combination of the earlier ones. Denote the first array by $A_{ij}$ and the second by $E_{kl}$. Each has a single top entry 1 in column zero. At the node their tests are

$$
0=\sum A_{ij} p_i(x)e_j(y),\qquad
0=\sum E_{kl} p_k(y)e_l(x),
$$

where $p_i(x)=c_i(x)$ below the top and $p_m(x)=c_m(x)+L_xP_{2m}(x)/x$, with the corresponding convention at $y$. For the array $A$ and $i<m$, write $j=m-i$. The row is

$$
\begin{aligned}
\sum_l A_{il} e_l
&=\alpha_i\left(e_j-\frac{r_y\sum_{j<l<m} w_l e_l}{z-r_y B_j}\right)+\beta_i e_m,\\
\alpha_i&=\frac{\sigma_x w_j}{(z-r_x C_i)(z-r_y B_{j-1})},\qquad
\beta_i=\frac{2m r_y\alpha_i}{z-r_y B_j}.
\end{aligned}
$$

Here $\sigma_x$ is $\delta(z-t)$ in the original first coordinate and $tz/H$ in the original second. In both cases $\sigma_x/(2m^2)\to1/\Lambda$. This follows from the product reproducer exactly as in [the row expansion](../aniso-odd/odd.md#1-rows-of-the-kernels), writing $\sum_{l<m}w_l e_l=2m e_m$. Exchange $x,y$ and their parameters for $E$.

Write $D_y=1+d_y/m$ and $D_x=1+d_x/m$. Both are $o(m)$. For the first array $\alpha_i=O(1/(i+D_y))$ and $\beta_i=O(1/(i+D_y)^2)$ since $z-r_y B_j\gtrsim m(i+D_y)$. The total variation (sum of absolute values) in ordinary columns is at most $2\alpha_i$, with signed sum

$$
\alpha_i\frac{z-r_y N}{z-r_y B_j}=O\left(\frac{D_y}{(i+D_y)^2}\right).
\tag{2}
$$

We record exactly what carries over from [the corner estimates](../axis/interior/corner.md#3-bounds-and-oscillation). The estimates (6)–(9) there on ordinary columns apply to both arrays, using endpoint weights $r_x/z,r_y/z$ in their respective variables. In (7) replace $i^{-2}$ by $D_y/(i+D_y)^2$, which has bounded sum. Bounds and variations on closed subintervals of $0<i/m<1$ are unchanged since both weights tend to one after multiplication by $z$. In (8) and (9) the end intervals still cost $O(\sqrt\epsilon)$ after normalization since $\alpha_i\lesssim1/i$.

For $i<m$ let $U_i=T_{2i}(x)+1-r_x C_i/z$ in the notation of the corner proof. With

$$
F=\min(1,(uD_y)^{-1/2})
$$

the exceptional coefficients satisfy

$$
\sum_{i<m}\beta_i (|U_i|+u^2|c_i(x)|)\lesssim uF.
\tag{3}
$$

Indeed the derivative estimate in (4) of that proof together with $C_i/z\lesssim(i/m)^2$ gives the summand factor $\min((iu)^{3/2},\sqrt{iu})$. Summing against $i^{-2}$ gives $O(u)$ by splitting at $1/u$. Summing just $\sqrt{iu}$ against $(i+D_y)^{-2}$ also gives $O(\sqrt{u/D_y})$. In particular $u D_y F/\sqrt a\le\sqrt{D_y/m}=o(1)$. For $E$ exchange coordinates as before.

## 3. The top waves at common zeros

Order the coordinates so $a\ge b$. Suppose first $a\to\infty$. Set

$$
H_x=T_{2m}(x)-L_x u^2 Z_{2m}(x)/x,\qquad
J_x=1+L_x u/(mx)
$$

and similarly for $y$. By the Legendre bounds and the Wronskian,

$$
u^2|p_m(x)|+|H_x|\asymp\sqrt a\thinspace  J_x .
\tag{4}
$$

Indeed $u^2(c_m,T_{2m}/u^2)/\sqrt a$ and $\sqrt a(P_{2m},-Z_{2m})$ are bounded columns of determinant 1. Write $\eta_x=u^2|p_m(x)|/(\sqrt a\thinspace J_x)$, and define $\eta_y$ likewise.

The second test and the ordinary estimate (6) of the corner proof give

$$
J_y\eta_y\lesssim 1/\sqrt a+\frac v{\sqrt b}|e_m(x)|
\lesssim 1/\sqrt a+\sqrt b/a^{3/2}.
\tag{5}
$$

We used (3) for the second array and $|e_m(x)|\lesssim1/(u\sqrt a)$. When $b$ stays bounded, the first term improves to $o(1/\sqrt a)$ by the oscillatory estimate (8) there with $h_i=v^2c_i(y)/\sqrt b$. Thus $\eta_y=o(1)$.

For the first test, the ordinary part is $o(\sqrt a)$ after multiplication by $u^2$, using (6) from the corner proof when $b\to\infty$ and (9) there when $b$ is bounded. For the exceptional term use

$$
e_m(y)=y p_m(y)/(2m)-(1+L_y/(2m))P_{2m}(y).
$$

By (3) its contribution divided by $\sqrt a$ is at most

$$
K\frac{\sqrt a}{b^{3/2}} F\thinspace  y J_y\eta_y
+K\frac{u F D_y}{\sqrt{ab}}.
$$

The last term is $o(1)$ by (3). The first is $o(1)$ by (5), using its sharper form if $b$ stays bounded. Hence $\eta_x=o(1)$ as well, and (4) gives

$$
|H_x H_y|\gtrsim\sqrt{ab}\thinspace  J_x J_y .
\tag{6}
$$

## 4. The shifted determinant

Use $K_l(x)$ and $D_{kj}(y)$ from [equation (2) of the corner proof](../axis/interior/corner.md#2-a-two-variable-determinant), with the weights in the corresponding variables replaced by $r_x/z,r_y/z$. For $k<m$, in particular,

$$
D_{k,m}=\frac{(1-r_y N/z) C_k+c_k(y)T_{2m-1}(y)}{2m}.
$$

Change the top entries as follows:

$$
U_m=H_x+\omega_x,\qquad
D_{mj}=H_y e_j(y)+\omega_y e_j(1),\qquad
\omega_y=1-r_y(M+L_y)/z=O(m^{-2})
$$

and define $\omega_x$ correspondingly. The last estimate follows from (1). After multiplying by $u^2v^2$ and dividing by the original second coordinate, the product part of the determinant at a common zero has value

$$
\sum_{i,j,k,l} A_{ij} E_{kl}
[U_i e_l(x)-p_i(x)K_l(x)]D_{kj}(y).
\tag{7}
$$

To see this in either order, take the coordinate divided differences in that order. Reversing both the polynomial and coordinate order changes the determinant by multiples of the two polynomials with multipliers given by mixed divided differences of the other polynomial, up to signs. This preserves the full determinant integrated against the residual functional. Its two contributions separately may change. The additional multiples integrate to zero by the degree bounds in [the continuation proof](../path.md). The shifts in the product part cancel by antisymmetry and the common zeros as in the corner proof.

In the coordinate with $L>0$ the actual univariate terms used are $Y c_k(Y)$, with an additional $L P_{2m}(Y)$ at the top. The shifted divided difference on $Y c_k(Y)e_j(Y)$ divided by $y$ equals that on $c_k e_j$, since $c_k e_j$ integrates to zero by oddness. For $P_{2m}e_j$ the result after division by $y$ is

$$
-v^2 Z_{2m}(y)e_j(y)/y-(r_y/z)e_j(1).
$$

Indeed the ordinary integral of $P_{2m}\Delta_y e_j$ is zero by orthogonality. This proves the rule for $D_{mj}$ and taking $j=0$ gives the pure shifted difference. When the modified coordinate comes first, only the latter formula is needed, with the variables exchanged.

The endpoint correction in this normalization is $O(1)$. At a corner $(X,Y)$ the numerator after clearing $(X-x)(Y-y)$ is the difference of the products of one polynomial at $(X,Y)$ and the other at $(x,Y)$. When the second coordinate is modified the numerator is even in $Y$, so averaging over $Y$ supplies the factor $y$ needed for the division. When the first coordinate is modified the numerator is independent of $X$, giving the factor $x$. The two scaled polynomials before division are $O(m^2)$ throughout by nonnegative Legendre coefficients, bounded scale factors after division by $m^2$, and original corner value one. The endpoint coefficient $\alpha\beta$ is $O(m^{-4})$.

## 5. Dominant contribution for $a\to\infty$

We prove that (7) equals $H_x H_y+o(\sqrt{ab}\thinspace J_xJ_y)$. As in [the equal-weight argument](../axis/interior/corner.md#5-dominance-in-the-determinant), group the first part of the bracket by $j$ and the negative part by $k$.

**First part, $j=m$.** Write $S_k=\sum_l E_{kl} e_l(x)$, so $S_m=1$. By the second test $\sum_{k<m}S_k c_k(y)=-p_m(y)$. Put $b_y=r_y/z$. We have

$$
\sum_k S_k D_{k,m}
=\frac{1-b_y N}{2m}\sum_k S_k C_k
+\frac{L_y(1-N b_y)}{2m}.
\tag{8}
$$

Indeed the unmodified top entry agrees with the formula for $k<m$ by the corner identity (2). The extra terms are

$$
-L_y\left(\frac{v^2 Z_{2m}(y)e_m(y)}{y}
+b_y N/(2m)+\frac{P_{2m}(y)T_{2m-1}(y)}{2my}\right).
$$

Use $v^2(Z_{2m}P_{2m-1}'-P_{2m}Z_{2m-1}')=-y$ by the Wronskian and recurrence. If $L_y=0$ the extra terms are absent. The sum $\sum |S_k|C_k=O(m^2)$ by the row masses $O(m/k^2)$ below the top. Since $1-b_y N$ is $O(D_y/m)$, (8) is $O(D_y)$. Its multiplier $\sum_i\beta_i U_i$ is $O(uF)$ by (3), giving $o(\sqrt a)$.

**Negative part, $k=m$.** The term with $H_y$ cancels by the first test. What remains is

$$
-K_0(x)\omega_y \sum A_{ij} p_i(x)e_j(1)=O(1).
$$

Indeed $K_0$ is bounded. Rows below the top give $O(m^2)$ in the sum, even with absolute values, by $|c_i|\le C_i$ and the positive row formula before introducing the exceptional column. The first test bounds $|p_m(x)|$ by the same order, including when $x$ is small.

**First part, $j<m,k=m$.** This is

$$
H_y\left[U_m+\sum_{i,j<m} A_{ij} U_i e_j(y)\right]
+O(\sqrt a\thinspace  J_x/m^2).
$$

The error uses (4) and $\sum_{i,j<m}|A_{ij}|\sqrt{i/m}=O(1)$. The sum in brackets apart from $U_m$ is $o(\sqrt a)$ by (6) in the corner proof if $b\to\infty$, and (9) there if $b$ is bounded. This gives the claimed leading term with the stated precision.

**Both parts, $j,k<m$.** For $l<m$ sum each ordinary row of $E$ against $e_l(x)$ or $K_l(x)/u^2$ first. The sum over $k$ of the absolute row values is $o(1)$ by (7) in the corner proof. The factor $D_{kj}$ is $O(\sqrt b)$ and independent of $l$. The sum of $|A_{ij}|(|U_i|+u^2|p_i|)$ over $j<m$ is $O(\sqrt a\thinspace J_x)$ by (4) and the same row estimate used for the error above. For $l=m$, writing $\beta_k'=E_{km}$, use $\sum_k\beta_k'|D_{kj}|\lesssim v$ and $|e_m(x)|+|K_m(x)|/u^2\lesssim1/(u\sqrt a)$ as in (5) of the corner proof. The total for this column is $O(J_x v/u)$.

**Negative part, $j=m,k<m$.** The front factor is $O(F/u)$ by (3). Split $D_{k,m}$ into its two summands in Section 4.

The term with $C_k$ is $O(D_y(k/m)^2)$. Summed with the ordinary $E$ entries against $|K_l(x)|$ it costs $O(D_y u^2/\sqrt a)$ by (6) of the corner proof. For $l=m$ it costs $O(D_y u/(m\sqrt a))$ by $\sum_k\beta_k'(k/m)^2=O(1/m)$. After multiplication by the front factor both are $o(1)$ by (3).

The term $c_k(y)T_{2m-1}(y)/(2m)$ is $O(v^{-1}\sqrt{k/m})$ and its absolute sum against $\beta_k'$ is $O(1/\sqrt b)$ since $\sum\beta_k'|c_k(y)|\lesssim1/v$. With the front factor included, the resulting costs for $l=m$ and $l<m$ are respectively

$$
O(1/\sqrt{ab}),\qquad O(u/(v\sqrt a)).
$$

The second suffices if $b\to\infty$. For bounded $b$ apply (8) of the corner proof with $h_k=v c_k(y)T_{2m-1}(y)/(2m)$. It has the required size and successive differences $O_\epsilon(1/m)$ on the middle rows by the first-solution recurrence as in Section 5 there. This gives $o(u/(v\sqrt a))=o(\sqrt{ab})$.

These estimates exhaust (7), passing to subsequences for the alternatives in $b$. The bounded endpoint correction cannot cancel the leading term by (6). Thus both radii stay bounded.

## 6. The same limiting obstruction

Restore the original coordinate order, and let $a,b$ now denote the positive limits of the two radii on a subsequence. Put $N_0=2m^2$ and $\delta_\ast=1/\Lambda$. Write $Q,G$ for the scaled polynomials of Section 1 before division by $y$. We show that the common zeros and determinant give precisely [the equal-weight system (1)](../axis/interior/limit/limit.md) with parameter $\delta_\ast$. The order of $a,b$ there is immaterial by symmetry.

Undo the exceptional columns. In the first array the row below the top acts on entries $V_l$ by

$$
\alpha_i\left(V_j+\frac{r_y\sum_{l=0}^j w_l V_l}{z-r_y B_j}\right),\qquad j=m-i.
$$

The other array interchanges the parameters. Since $\sigma_x/N_0,\sigma_y/N_0\to\delta_\ast$ and $r_x,r_y\to1$, both have exactly the row limit (3) of that proof with $\delta_\ast$ in place of its $d$. Use the shifts of the second solutions in Section 1 there. The limits of the ordinary entries $p_i/N_0,U_i,e_l,N_0 K_l,D_{kj}$ are unchanged, since $N_0r_x/z,N_0r_y/z\to1$. The top terms also have the same limits. Indeed $L=o(m^2)$, $y\to1$ and $v=O(1/m)$, so the extra terms $L P_{2m}/(yN_0)$ and $L v^2 Z_{2m}/y$ tend to zero. Also $\omega_y\to0$. In particular the limits of $D_{mj}$ and of the pure derivative entry $p_m(y)/N_0$ are $T(b)p_{j/m}(b)$ and $f(b)$ in the notation of that proof, with the first expression evaluated at the limiting index.

For clarity, the domination in Section 2 there applies to both arrays. Each uncorrected row below the top has positive mass $O(m/i^2)$. The bounds $|U_i|+|p_i|/N_0\lesssim(i/m)^{3/2}$ and $|D_{kj}|\lesssim(k/m)^{3/2}$ persist, using boundedness at the modified top. In the negative part with $k=m$ the same cancellation as in Section 5 leaves $O(|K_0|)=O((1+\log m)/m^2)$. In the other rows $|N_0 K_l|\lesssim\sqrt{m/(l+1)}$, whose weighted mean through $l=m-k$ is $O((1-k/m)^{-1/2})$. Thus both ends of either row sum cost $O(\sqrt\epsilon)$ on intervals of relative length $\epsilon$, justifying the same compact Riemann limits.

The two tests now give $f(a)=f(b)=c$ and $c+\delta_\ast I(f[a],f[b])=0$. The two limiting arrays coincide, so the quadratic cancellation of Section 3 there applies verbatim to (7). For the endpoint correction we have, by parity and the two tests,

$$
-\alpha\beta [Q(1,1)G(x,1)-xG(1,1)Q(x,1)].
$$

Both corner values divided by $N_0$ tend to $\delta_\ast$ by the scales in Section 1. The difference $(G(x,1)-Q(x,1))/N_0$ tends to $1-f(a)$ by symmetry of $I$, since the mixed terms have interchanged arguments. Thus the correction tends to $\delta_\ast(c-1)$. This gives the second line of the same system, which the [exclusion proof](../axis/interior/bessel/exclusion.md) rules out. This proves the proposition.

**Consequence.** For all sufficiently large odd half degrees, the continuation succeeds for every weight ratio. Indeed a sequence of failures would supply interior triples by [continuation](../path.md). After passage to a subsequence, either $t$ stays bounded above by some $T<1$, excluded by [the fixed anisotropy argument](../aniso-odd/odd.md), or $t\to1$, excluded here. The rule has distinct simple interior points and strictly positive weights for $0\le t<1$. At $t=1$ we obtain a nonnegative limiting rule by compactness. Since the normalized square gives equality in the residual test, the conjecture follows for all sufficiently large total degrees congruent to 2 or 3 modulo 4, uniformly over all directional weights. This does not give an effective first degree.

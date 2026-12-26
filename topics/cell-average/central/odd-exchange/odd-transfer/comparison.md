# Centered cells on the angular rectangle

Use [the definitions of the mixed terms](README.md#2-angles-and-normalization). In this section $1\le b\le a\le513$ denote scaled angles. We justify the routine `compare` in [profile.cpp](profile.cpp). The row and column both use their terminal slopes. Every comparison below holds at the proposed triple, so both radii are at least one.

The argument adapts the centered-cell method and quadratic step improvement in the agent-assisted verification of the even projection. We give the estimates here to specify the changes for even $N$.

## 1. Transfer errors

Use the [real radial transfer](../../explicit/limitgap/README.md#1-the-radial-integral) and the functions $T,\tau,\nu,Q$ in [the ordered estimate](ordered.md#1-transfer-and-coefficient-bounds). Here they take angles as inputs. Fix an angle $c$, $\alpha=c\epsilon<.063$, $w=\sin\alpha$ and $W=Nw$. We have $W/c\ge .9993$, $\tan\alpha/\alpha-1\le .335\alpha^2$ and $1-\alpha/\tan\alpha\le .34\alpha^2$ by the elementary Taylor inequalities for sine and cosine.

For discrete transfer from index $k$ to $j\ge1$, its squared norm is at most

$$
\min\left(1,\frac{j\alpha+3.36}{k\alpha}\right).
$$

Indeed use the derivation of $T$ with $(10/3)\alpha/w<3.36$. The same bound at $j=0$ follows from the regular vector estimate below, or by contraction from $\lceil1/w\rceil$. In particular we may bound the transfer from $N$ to $k$ by $T(c,q)$ with $q=k\epsilon$. In the bound for the discrete second component divided by $q$, replace $Q(c,q)$ by

$$
\min\left(T(c,q)/q,\ 1.01\tau(c)/\sqrt q,\ 1.86\sqrt c(1+\log(1/q))\right).
$$

This follows from the radius comparison and the component proof in [the ordered estimate](ordered.md). The terminal regular vector $(P_N,wP_N'/N)$ has norm at most $\nu(c)$ since $.8\tau(W)/\sqrt W\le .802\tau(c)/\sqrt c$. At general degree $k$ the regular norm is bounded by $\min(1,1.41/\sqrt{cq})$ by [transfer (4)](../../explicit/transfer.md#2-the-usual-solutions). All the unrelaxed bounds, including $Q(c,q)$, hold for the continuum quantities by passage to the limit or [the earlier radial comparison](../oddshift/exterior.md#1-the-two-estimates).

**Lemma 4.** At $q=k\epsilon$ with $k\ge2$ the discrepancy between the discrete and continuous backward transfers is bounded by

$$
P(c,q)+T(c,q)c\epsilon,\qquad
P(c,q)=c\epsilon\left[\min\left(1/12,\epsilon/(6q)\right)+.261c\epsilon\log(1/q)\right].
$$

For the regular vector at that degree, the discrepancy from $(J_0(cq),J_1(cq))$ is at most

$$
G(c,q,d)=c\epsilon\left[
.51 d+\min(1/6,.38/\sqrt{cq})+.261c\cdot10.1 E\min(1,2.8/\sqrt{cq})
\right]
$$

whenever $d$ bounds the norm of the discrete regular vector.

**Proof.** Use the [symmetric step](../../explicit/limitgap/transfer.md#1-a-symmetric-step) conjugated by the rotation through $\alpha/2$. In its step from $j$ to $j-1$ the linear error is at most $\alpha/(6j(j-1))$. For $j=1$ use only the first row, with zero linear error. In the second-order term both unsigned diagonal coefficients of the continuous step are between $(j-1)/(2j)$ and $1/2$ by the insertion formula there. The two symmetric coefficients are their common interval midpoint $(2j-1)/(4j)$. This costs $\alpha^2/(4j)$, and the higher orders cost at most $\alpha^3/(6j(1-\alpha/4))$ by the same insertion proof. Their sum is below $.261\alpha^2/j$.

Telescoping from $N$ to $k$ gives $P$ by contraction, since $\sum_{j=k+1}^N 1/j\le\log(N/k)$. Removing the two half rotations costs at most $\alpha T(c,q)$. For the regular comparison use the first row of the transfer from $k$ to zero. Undoing the half rotations there costs $(\alpha/2+\alpha^2/8)d\le.51\alpha d$ as in the symmetric proof.

The linear errors sum to at most $\alpha/6$. For their weighted estimate telescope with discrete factors from $k$ to $j$ and exact factors from $j-1$ to zero. After multiplication by $\sqrt{k\alpha}/\alpha$ the cost is bounded by

$$
\frac16\sum_{j\ge2}\frac{\sqrt{j\alpha+3.36}}{j(j-1)}
\le\frac16\left(2.1\frac{15}{16}+\frac{1.834}{16}
+.251(16^{-3/2}+2/\sqrt{16})\right)<.38 .
$$

For the tail use $\sqrt j/(j(j-1))\le(j-1)^{-3/2}$ and integration. For the quadratic errors the two product norms times $\sqrt{k\alpha}$ are at most
$\sqrt{j\alpha+3.36}\min(1,1.41/\sqrt{(j-1)\alpha})<2.8$, using the regular row at the lower end. Take the minimum as one for $j=1$. The product is largest at the transition $(j-1)\alpha=1.41^2$. Now $\epsilon(1+\log N)\le10.1E$, proving the claim. $\square$

In `profile.cpp` the functions `defect` and `reg` implement $P,G$. The symbol `e` in the routine is any upper bound on the local $\epsilon$.

## 2. The two columns

Use the symbols $H_V,Q_V$ of [the radial integral](../../explicit/limitgap/README.md#1-the-radial-integral) and $H_V^N,Q_V^N$ of [the odd projection](../oddshift/projection.md#2-matching-the-terminal-vectors). Here $Q_V$ denotes a component, while $Q(c,q)$ denotes a nonnegative majorant. Multiply the $R$-state by $w_Y$ and the $C$-state by $w_X$ when estimating their magnitudes or differences. Keep the $E$-state unchanged. These are exactly the weight factors needed to bound the two products with the common multiplier $t$, since the unused weight is at most one. Define

$$
A(c)=\epsilon+.34(c\epsilon)^2+
3.03\sqrt{1+4/c^2}\thinspace c\epsilon^2 .
$$

The difference of the weighted terminal $R$- or $C$-vectors is bounded by $A(c)$ on the corresponding axis. Indeed in the notation of [the terminal comparison](../oddshift/projection.md#3-transfer-estimates-in-the-enlarged-angular-range), $p_\ast=(1+\epsilon)d_\ast\tan\alpha/\alpha+\delta\epsilon\tan\alpha$. The relative change of $(w_Z,d_\ast)$ is at most $A(c)$ because its norm is at least $1/\sqrt{1+4/c^2}$ and $\delta\le3$. Its norm does not decrease. Inversion in the unit circle therefore gives the assertion after multiplying by $w_Z$. Its unit direction also changes by at most $A(c)$, by expanding the squared distance. Since $E_N^\ast$ is the rotated unit direction times the inner product with the regular vector with second entry negated, its terminal norm and the limiting one are bounded by $n_b=\nu(b)$, and the terminal change costs at most $G(b,1,n_b)+2n_b A(b)$.

Use $t_a=T(a,h)$, $t_b=T(b,l)$, $q_a=hQ(a,h)$, $q_b=lQ(b,l)$ and $\mathcal K=2/(h(1+l))$. By Lemma 4 the transferred state discrepancies are bounded by

$$
\begin{aligned}
d_R &=P(a,h)+t_a(a\epsilon+A(a)),\\
d_C &=P(b,l)+t_b(b\epsilon+A(b)),\\
d_{E0}&=G(b,1,n_b)+n_b(b\epsilon+2.01 A(b)),\\
d_E &= n_b P(b,l)+t_b d_{E0}.
\end{aligned}
$$

For $D(h)=hJ_1(ah)/a$ and $D_j^N=S_j(y)/N^2$, the magnitude of $D$ and the discrepancy satisfy

$$
\begin{aligned}
d&=\min(h^2/2,h/a,.91\sqrt h/a^{3/2}),\qquad |D|\le d,\\
d_D&=\frac h a\left[G(a,h,d_w)+.34(a\epsilon)^2 d_w\right],\qquad |D_j^N-D|\le d_D,
\quad d_w=\min(1,1.41/\sqrt{ah}).
\end{aligned}
$$

Use the radial bounds in [the exterior estimate](../oddshift/exterior.md#1-the-two-estimates) for $d$. The finite derivative is $h/a$ times the regular second component times $a\epsilon/\tan(a\epsilon)$.

For the two column functions $Y=Z_E/b$, $Z_C$ in the radial integral and $Y_i^N,Z_i^N$ in [projection (3)](../oddshift/projection.md#2-matching-the-terminal-vectors), use

$$
\begin{aligned}
Y_0 &= n_b\min(b\log(1/l),q_b/l+\mathcal K t_b/b),&
Z_0 &= bq_b/l+\mathcal K t_b,\\
Z_n &=1.01b\min(t_b/l,1.01\tau(b)/\sqrt l,1.86\sqrt b(1+\log(1/l)))+\mathcal K t_b .
\end{aligned}
$$

They bound $|Y|$, $w_X|Z_C|$ and $w_X|Z_i^N|$, respectively, by the radial identity and the transfer estimates.

**Lemma 5.** Write $r=.34(b\epsilon)^2$, $e_h=\epsilon/h$, $e_l=\epsilon/l$. The discrepancy $w_X|Z_i^N-Z_C|$ is bounded by

$$
d_Z=(\mathcal K+1.002 b/l)d_C+
(1.004\epsilon\mathcal K+r)bq_b/l+2e_h\mathcal K t_b .
$$

For $|Y_i^N-Y|$ take $d_Y$ to be the minimum of the following three bounds.

$$
\begin{aligned}
&(\mathcal K/b+1/l)d_E+n_b(\mathcal K r t_b/b+3\epsilon q_b/l)+2e_hY_0,\\
&\frac{bh}l\left[n_b\left(\min(1,4.1\epsilon\mathcal K)+2.1e_l+
.2(b\epsilon)^2+3.1 b\epsilon+P(b,l)\right)+d_{E0}\right],\\
&2.17n_b b\log(1/l).
\end{aligned}
$$

**Proof.** In [projection (3)](../oddshift/projection.md#2-matching-the-terminal-vectors) let $P_{-}=B_{w_X}^{-}(l)$, $P_{c}=C_{w_X}(l)$, $K=(1-w_X l^2)/2$. Then $1/P_{-}\le\mathcal K$, $1-P_c/P_{-}=w_X l\epsilon/P_{-}$, $1-K/P_{-}\le2e_h$, $P_c/K\le1+3\epsilon$ and $P_c/P_{-}\le1$. Use these inequalities directly in $Z_i^N$, with $|\tan(b\epsilon)/(b\epsilon)-1|\le r$.  For $Y_i^N$ compare first with $(K/P_{-})Y$, then restore the factor, at cost at most $2e_hY_0$. This gives the first estimate there.

For the second use [projection (4)](../oddshift/projection.md#2-matching-the-terminal-vectors) term by term against the radial identity

$$
Y(l)=b\int_l^1\frac{K(y')}{K(l)}H_E(y')\thinspace \frac{dy'}{y'} .
$$

On $l_p-2\epsilon\le y'\le l_p$ the two gap ratios $B_{w_X}^{-}(l_p)/P_{-}$ and $K(y')/K(l)$ lie in $[0,1]$. Their difference is at most $4.1\epsilon\mathcal K$, since $|B_{w_X}^{-}(l_p)-K(y')|\le3.01\epsilon$ and $P_{-}-K\le1.01\epsilon$ by the explicit scaled gaps. Also

$$
\left|\frac{S}{b}\left(1+\frac1{4p-2}\right)\frac{y'}{l_p}-1\right|
\le2.1 e_l+.2(b\epsilon)^2 .
$$

Indeed $1-y'/l_p\le2\epsilon/l_p$, $1/(4p-2)\le\epsilon/l_p$ and $1-S/b\le (b\epsilon)^2/6$. Compare the rotated discrete height directly with the continuous one. Rotation and movement through a cell together cost at most $3 b\epsilon n_b$ since $H_E'=bQ_E$. The transfer error is at most $n_b P(b,l)+d_{E0}$ because $l_p\ge l$. Use the norm bound $n_b$ on the discrete state for the scalar discrepancies and integrate $dy'/y'\le dy'/l$. Finally the recurrence alone gives $|Y_i^N|\le1.17 n_b b\log(1/l)$, yielding the third alternative. $\square$

## 3. Summation and the omitted ends

Let $k=1/(h(1+hl/2))$. Write $\kappa$ now for the continuous coefficient, $k_i$ for the upper bound on $\kappa_j$ in [the ordered estimate](ordered.md#1-transfer-and-coefficient-bounds), and

$$
d_k=k\min(1.51,6\epsilon+2.01e_h+1.01e_l).
$$

Then $\kappa\le k$ and $|\kappa_j-\kappa|\le d_k$. In fact [the scaled gap bounds](../oddshift/coordinates.md#1-both-terminal-coefficients) put $\kappa_j/\kappa$ between $(1+3\epsilon)^{-2}$ and $(1+1.01\epsilon)(1+.5 e_l)/(1-e_h)$. Use $e_h,e_l\le1/2$.

For each centered cell $[h-\epsilon,h+\epsilon]$ and point $x_0$ in it, $y_0=1-x_0$, take the following bounds at the center $h$. They account first for the coefficient change on the continuous products and then for the changes within those products.

$$
d_k(t_aY_0+d Z_0)+
k_i\left[d_R Y_0+t_a d_Y+d_D Z_n+d\thinspace d_Z+50E(d+d_D) Z_n\right].
\tag{5}
$$

The last term accounts for $\beta$ in [the normalized test](README.md#2-angles-and-normalization). To cover the centers use $e=\min(E,x_0,y_0)$, $h\in[\max(x_0-e,2x_0/3),\min(1,x_0+e)]$ and the analogous range for $l$ in terms of $y_0$. These are the arguments of `Rad r` in `compare`. The component comparisons here precede the coefficient change when using the triangle inequality from the finite sum toward the integral. Thus only the continuous products multiply $d_k$.

The error of the midpoint rule over a cell costs at most $\epsilon$ times the integral of the absolute derivative. This follows by integrating the fundamental theorem of calculus on the two half cells. The following derivative majorant is evaluated at the integration point itself, using $h=x_0$, $l=y_0$, as in `Rad c`. Set $p=\min(1,.8/\sqrt{ah})$, $w=1/h+1/l$. The majorant is

$$
k\left[
Z_0(d w+hp)+d(b^2 t_b/l+bq_b\mathcal K+\mathcal K^2 t_b)
+t_a(b n_b t_b/l+Y_0(\mathcal K+w))+a q_aY_0
\right].
$$

Indeed $|\kappa'|\le\kappa w$ by logarithmic differentiation, using $w_Y h/J\le1/l$ and $w_X l/K\le1/h$. Also $|D'|\le hp$, $w_Y|H_R'|\le a q_a$, and the derivative of $Y$ follows from its integral representation. For the remaining term differentiate $Z_C=bQ_C/l+w_X H_C/K$ using $(Q_C/l)'=-bH_C/l$. Multiplication of the derivative majorant by $e$ and addition to (5) is the return value of `compare`.

The omitted ends have length $\epsilon$ each. Bound them by integrals over intervals of length $E$ instead. At the left use the bound

$$
1.001\thinspace T(a,E)b n_b+.56
$$

on the integrand. In fact $\log(1/l)/h\le1/(1-E)$ and $d Z_0/h\le h b\tau(b)/(2\sqrt l)+1/(1+l)<.56$. At the right, $1/h\le1.001$ and $\mathcal K<2.01$. Average $\log(1/l)$ over $0<l<E$ to get $1+\log(8192)<10.8$. This gives the cost

$$
1.001 E\left[
n_b\min(10.8b,1.83\sqrt b\cdot11.8+2.01/b)
+\min(1/2,1/a,.91/a^{3/2})(1.83b\sqrt b\cdot11.8+2.01)
\right].
$$

These are the bounds in `ends`. Together with [the ordered remainder](ordered.md) they give the interior cost in Theorem 1.

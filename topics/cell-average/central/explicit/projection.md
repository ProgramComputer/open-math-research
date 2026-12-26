# Removing the endpoint terms in the even determinant

Research argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). Use the [matrix identity](../even-axis/matrix.md), [two expansions](../even-axis/localize.md#2-two-expansions-of-the-kernel) and [projection argument](../even-interior/interior.md). Here $N=n+1=2m+1$, $1/4\le t\le1$ and the bend $e$ is [the effective choice](../effective-even/horizontal.md). Work at a proposed triple $Q=G=W_e=0$ with $0<s,r<1$, and put $u=\sqrt{1-s^2}, v=\sqrt{1-r^2}$.

We replace the divided differences by transfers of homogeneous solutions. The endpoint subtractions then occur in one explicit low-order term. The larger of the two radii $Nu,Nv$ determines which expansion to use.

## 1. Projection at a triple

Take the second solutions shifted so that $Z_0=0$ at each point. In the vertical projection use

$$
L^2=t^2r^2+d^2 v^2/N^2,\qquad
\beta=\frac{trP_N(r)-dv^2 P_N'(r)/N^2}{L^2},
\quad \gamma=\frac{trZ_N(r)-dv^2 Z_N'(r)/N^2}{L^2}.
$$

This is the projection of Lemma 2 of the interior argument with $\ell=d/(tN^2)$. The same Wronskian gives $\Psi(g)=r$. Write $p=P_N(s)$, $D_{2i}=P_{2i+1}'$ and put

$$
H=\Phi+sp\mu_a,\qquad J=\Psi+r^2\beta\mu_b .
$$

On even Legendre polynomials of positive degree and on $D_{2i}$ these operations replace the underlying solution $P_l$ by, respectively,

$$
u^2(p Z_l-Z_N(s)P_l),\qquad
rv^2(\beta Z_l-\gamma P_l).
$$

On derivative entries differentiate $P_l,Z_l$ only. This follows from (1) of the matrix identity. In particular $H(D_n)=1$, $J(D_n)=tr^2/L^2$ and
$D_n(r)-(g(r)/r)J(D_n)=-d\beta$.
Let $F=f(s)$, $X=H(f)$, and write $X_0=H(f_0)=1+\delta u^2/N$. Put

$$
\lambda=1-ehv^2,\qquad
M_f=\lambda\delta-e(1-hv^2)\zeta K u^2,\qquad
E_1=1-\frac{2h v^2}{3(1-b)}.
$$

Since $\mu_a(f_0)=\mu_a(f_2)=0$, $X$ equals the earlier projection. We have

$$
F=XD_n(s)+spM_f.
\tag{1}
$$

Indeed $P_n=sP_N+u^2D_n/N$ and

$$
P_{n-2}-P_n=\frac{2n-1}{n-1}
\left[\left(\frac{2n+1}{n}s^2-1\right)P_n-\frac{N}{n}sP_N\right].
$$

Insert these in $f=\lambda f_0+e(1-hv^2)\zeta(P_{n-2}-P_n)$ and use the formula for $X$ in the projection argument. The identity is linear and holds also for $Z$ in place of $P$, with $X,M_f$ unchanged.

**Lemma 1.** At a triple,

$$
0=\mathcal T(Q)+(1-b)sp\beta[\delta-e\zeta K u^2 E_1],
\quad
\mathcal T(A\otimes B)=H(A) B(r)+(X A(s)-F H(A))J(B).
\tag{2}
$$

**Proof.** Start with equation (1) of the projection argument. Since $\mu_a Q=\delta(1-b)D_n/d$ by the second expansion, replacing $\Phi$ by $H$ adds to the tensor expression

$$
sp\frac{\delta(1-b)}{d}(D_n(r)-F\Psi(D_n))
=-sp\delta(1-b)\beta(1-r^2 F/z).
$$

Here $F=g(r)/r$. Replacing $\Psi$ by $J$ then adds $r^2\beta(1-b)(XD_n(s)-F)$ since $\mu_b Q=(1-b)D_n$. Subtract both changes from $p\beta E$ in (3) of the matrix identity. Using (1) and $\bar f(s)-F=ehv^2 f_2(s)$ yields the stated correction. $\square$

## 2. Choosing the order

Let $\rho=\delta(z-t)/(d(z-1))\le1$. Put $T_j(\alpha)=z-\alpha C_j$ and

$$
W_j(\alpha)=P_{2j}+\frac{\alpha}{T_j(\alpha)}D_{2j}.
$$

In each order set $j=m-i$ and $1\le i\le m-1$. By [the two expansions](../even-axis/localize.md#2-two-expansions-of-the-kernel), the terms of $Q$ with these indices have the form

$$
a_i D_{2i}(\text{row}) W_j(\alpha)(\text{column}),\qquad
a_i=\frac{\delta(z-t)(4j+1)}{T_i(\alpha')T_{j-1}(\alpha)}.
$$

In the first order take row $s$, column $r$, $\alpha=t,\alpha'=1$. In the second take row $r$, column $s$, $\alpha=1,\alpha'=t$. The remaining terms and the correction in (2) contribute a scalar $B_0$.

**Lemma 2.** Put $c_0=(2n+1)/\zeta$ and

$$
B_\ast=\rho X tr^2/L^2+
\rho d\beta[u^2 Z_N(s)-asp-(1-a)sp u^2 e\zeta K E_1/\delta].
$$

In the two orders respectively we have

$$
\begin{aligned}
B_0&=B_\ast+1-sp M_f J(1)
-\frac{\rho d}{T_{m-1}(t)}\mathcal T(1\otimes D_{n-2}),\\
B_0&=B_\ast+c_0 X_0+c_0(X f_0(s)-F X_0)J(1).
\end{aligned}
$$

**Proof.** The term $\rho D_n(y)$ in both orders contributes
$\rho(Xtr^2/L^2-d\beta H(1))$. Add the last term of (2) and use $H(1)=sp-u^2 Z_N(s)$ to get $B_\ast$. The remaining terms in $Q$ outside the mixed sum are $D_n(x)-\rho d D_{n-2}(y)/T_{m-1}(t)$ in the first order and $c_0 f_0(x)$ in the second. This uses $D_n-D_{n-2}=(2n+1)P_n$. Apply (1) and (2). $\square$

**Order convention.** Use the first order if $u\ge v$ and $r>1/2$. Otherwise use the second order. Write $w$ for the sine corresponding to the row and $b_0$ for that corresponding to the column, so $(w,b_0)$ is either $(u,v)$ or $(v,u)$. The radii $R=Nw$ and $S=Nb_0$ satisfy $S\le1.16 R$.

## 3. Transfer of the mixed terms

Use [the transfer coordinates](transfer.md). On an axis with sine $w$ a linear operation obtained by replacing $P_l$ by $w^2 p_l$ and the derivative by $w^2 p_l'$ has state $(h_l,q_l)=(w^2p_l',lw p_l)$. In particular its value on $D_{2i}$ is $h_{2i+1}$. For any $j\ge1$ its value on $W_j(\alpha)$, with $k=2j+1$, is

$$
W_j^\flat=w^2 p_{k-1}+\frac{\alpha h_k}{T_j(\alpha)}
=\frac{xw q_k}{k}+\left(\frac{w^2}{k}+\frac{\alpha}{T_j(\alpha)}\right)h_k,
\tag{3}
$$

where $x$ denotes that coordinate. The four operations needed have the following terminal states. Here $\mathrm{ev}$ is evaluation on the corresponding axis.

| Operation | Sine | State at $N$ |
|---|---|---|
| $H$ | $u$ | $(1,0)$ |
| $J$ | $v$ | $(tr^2/L^2,rdv/(NL^2))$ |
| $X\mathrm{ev}-F H$ | $u$ | $p(-sM_f,XN/u)$ |
| $\mathrm{ev}-F J$ | $v$ | $\beta(-d,trN/v)$ |

The first two follow by the Wronskian. For the third, (1) gives the first entry and $H$ on the underlying solution $P_N$ has value zero by the formula for the replacement. For the fourth use $F=g(r)/r$ and the first formulas of Section 1. These are identities for the underlying solutions at the top, before restricting the operation to the even polynomials. In particular $H(1)$ and $J(1)$ always use the derivative at degree one.

The mixed part is a sum $S_1+S_2$. Write $\mathcal A,\mathcal B,\mathcal C$ for the three operations and $b_1$ for the coefficient given here.

| Order | $\mathcal A$ | $\mathcal B$ | $\mathcal C$ | $b_1$ |
|---|---|---|---|---|
| First | $H$ | $\mathrm{ev}-F J$ | $J$ | $X$ |
| Second | $J$ | $X\mathrm{ev}-F H$ | $H$ | $1$ |

Then by (2),

$$
S_1=\sum_i a_i\mathcal A(D_{2i})\mathcal B(W_j(\alpha)),
\qquad
S_2=b_1\sum_i a_i D_{2i}(\text{row})\mathcal C(W_j(\alpha)).
\tag{4}
$$

**Lemma 3.** Assume $R\ge2^{24}$. Then
$|X-1|<30/N$, $|X_0-1|\le6/N$, $|M_f|<21$. The terminal norms of $\mathcal A,\mathcal C$ are respectively at most $1.001,4$. Moreover $|b_1|\le1.001$, and $\mathcal B$ has terminal norm at most

$$
\frac{N}{b_0}\eta,\qquad
\eta=\min(1.001,1.41/\sqrt S),
$$

where for $S\ge100$ we can instead take $\eta=.81/\sqrt S$ here and in (5). We have

$$
|\mathcal B(W_m)|\le3 b_0\eta.
\tag{5}
$$

**Proof.** Use $0<\delta<6$ from [the horizontal estimates](../effective-even/horizontal.md), $e<2/n$, $e\zeta K/\delta<1.501$, $h\le5/2$ and the formula for $X$ in the interior argument. They imply the three scalar bounds. The terminal norm of $J$ is $r/L\le1/t\le4$, and for the second order
$L^2/r^2\ge t^2+(1-t)^2 R^2/4\ge1/(1+4/R^2)$.
The bounds for $\mathcal B$ use (4) of [the transfer estimates](transfer.md) on $|p|$ or $|\beta|L$ and the indicated terminal states.

For (5) in the first order, (3) gives $\mathcal B(W_m)=-\beta v^2(t+d/N)$. Use $r>1/2$ and $v^2(t+d/N)\le3vL$. In the second order, (3) gives

$$
\mathcal B(W_m)=sp[X-M_f(u^2/N+1/\delta)]
=sp e(1-hv^2)\zeta K u^2(1/(2n+1)+1/\delta),
$$

using (1) and the formula for $X$. Its magnitude is at most $2.26|p|u^2$. $\square$

# Excluding unequal-weight radial triples

Argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), [independent agent-assisted review](review/review.md) passed after corrections. No Lean or Rocq verification.

**Proposition 1.** The radial system [equation (7)](odd.md#3-the-common-radial-correction) has no solution with $0\le t<1$, $a,b>0$.

The weight acts in two places. It modifies the endpoint wave and regularizes one of the two denominators. We use the common-value equation to place the larger radius first in the determinant even if it belongs to the modified coordinate. The large-radius estimates then need only one additional error term. For smaller arguments we use an explicit [interpolation certificate](certificate.md) uniform in the weight.

## 1. Ordering the two arguments

Use the profiles, positive constant $\kappa$ and decimal choice of the wave in [the isotropic exclusion](../axis/interior/bessel/exclusion.md#1-the-wave). Write $G_s,H_s$ as in [the reduction](odd.md#3-the-common-radial-correction).

First $a,b>1$. For $a\le1$, $f(a)>1/2$ by the series. The bounds
$|f(b)|\le .66/b^{3/2}$ and $|p(b)|\le1.8/(\kappa\sqrt b)$ imply $b<1.5$. The second inequality follows from $\Im D'(b)=2\kappa b p(b)$. Thus $f_l(b)>0$ for $l>0$ and $p_h(a)>0$ for $h<1$. Integrate $I_t(f_a,f_b)$ by parts so the derivative falls on $f_h(a)/(1-h^2)$, giving a positive integral, impossible in (7). For $b\le1$, the alternating series gives $p(b)\ge2/9$ and $f(b)>1/2$, so $f(a)\ge2/9$ and $a<2.1$. In this range $f$ decreases since
$-\partial f/\partial (x^2)\ge1/2-x^2/6+x^4/48-x^6/720>0$.
The series through degree eight yields $0<f(1.6)<2/9$ by taking its degree-six and degree-eight truncations. Thus $a<1.6$, so $f_h(a)>0$ for $h>0$. The original integral is positive since $p_l(b)>0$ for $l<1$, again a contradiction. The same truncated series justify the sign of $f_l$ used in the first case.

Write $A\ge B$ for the ordered arguments. Attach weights $(r,s)$ to them so that the original pairs are $(a,1),(b,t)$. Put $h+l=1$ and

$$
J=1-h^2,\quad K=1-l^2,\quad
J_r=1-rh^2,\quad K_s=1-sl^2 .
$$

For the second argument define

$$
w_s(l)=H_s(B) f_l(B)-G_s(B)D(Bl)
=\frac{\Im(D(Bl)\overline{H_s(B)})}{\kappa B^2},
\qquad \psi_s(l)=\frac{w_s(l)}{K_s}.
$$

In particular $w_s(1)=1-s$, $w_s'(1)=-2s$ by the Wronskian. For $s<1$ direct differentiation gives $\psi_s(1)=1$, $\psi_s'(1)=0$. For $s=1$ the differential equation gives $w_1''(1)=w_1'(1)=-2$, so $w_1(l)=1-l^2+O((1-l)^3)$ at one. The same endpoint values therefore hold for $\psi_1$. At zero $\psi_s(0)=G_s(B)$.

**Lemma 2.** At a solution of (7),

$$
\begin{aligned}
0={}&\Lambda(t)F+t S,\qquad F=H_r(A)H_s(B),\\
S={}&\int_0^1
\frac{D(Ah)}{J_r}\thinspace \psi_s'(l)
+\frac{H_r(A) f_h(A)}{J_r}
\left(\frac{D(Bl)}{K_s}\right)' \thinspace dh .
\tag{1}
\end{aligned}
$$

Every prime in an integral differentiates the function of its own index before substituting $l=1-h$. All integrals extend over both summands.

For the original order $(A,B)=(a,b)$, substitute $U_a=D(ah)+J$ and $U_b=D(bl)+K_t$ in (7). The terms involving $U_a$ combine against the derivative of $\psi_t(l)-c$. The extra constant from $U_a/J$ contributes $1-c$, canceling $c-1$. This proves (1) in that order. To interchange arguments write

$$
U=\frac{D(ah)}J,\quad V=\frac{D(bl)}{K_t},\quad
P=\frac{f_h(a)}J,\quad Q=\frac{f_l(b)}{K_t}.
$$

Since $f(a)=G_t(b)=c$, the integrand equals $H_t(b)U Q'+(D(a)P-cU)V'$. Integration by parts transfers the derivatives and gives the reverse order. The boundary expression $H_t(b)U Q+(D(a)P-cU)V$ tends to $-1$ at both ends. At $h=1$ use $\psi_1(1)=1$ in the first variable, and at $h=0$ use $w_t(1)=1-t$. The original and reversed integrands are integrable by the bounds below.

## 2. Large radii

We compare (1) with the [isotropic tail estimates](../axis/interior/bessel/exclusion.md#3-bounds-at-infinity). For $X\ge1$ and $0\le p\le1$,

$$
\frac{p}{|H_p(X)|}\le\frac1{1.74\sqrt X},\qquad
\max_{0\le l\le1}|D(Xl)|\le
\begin{cases}
1.91\sqrt X,&X\ge1,\\
1.802\sqrt X,&X\ge8 .
\end{cases}
\tag{2}
$$

The first inequality follows from $|\Im(\overline{H_p}D')|=2p\kappa X$ and $|D'|\le3.6\sqrt X$. For the second, on $0\le z\le1/2$ integrate the derivative estimate to get $1+2.4z^{3/2}$. Above $1/2$ use $|D(z)|\le.9\sqrt{4z+1/(2z)}$ from the proof of the [wave estimates](../axis/interior/bessel/exclusion.md#1-the-wave).

The equations

$$
w_s''-w_s'/l+4B^2w_s=0,\qquad
\psi_s''-\left(\frac1l+\frac{4sl}{K_s}\right)\psi_s'+4B^2\psi_s=0
$$

show by differentiation that both energies $y'^2+4B^2 y^2$ increase. In particular $|\psi_s|\le1$, $|\psi_s'|\le2B$. For all $s$,

$$
\frac{s|\psi_s'(l)|}{|H_s(B)|}
\le
\frac{2.2\sqrt l+2l\min(1,1/(BK))}
{1.74\sqrt B\thinspace K}.
\tag{3}
$$

Indeed differentiate $w_s/K_s$ and use $K_s\ge K$. After multiplication by $1.74\thinspace s\sqrt B/|H_s|$, the derivative of $w_s$ costs at most $1.74\cdot3.6\sqrt l/\kappa<2\sqrt l$. By (2) and $|\psi_s|\le1$, the scaled value of $\psi_s$ is at most $\min(1,1.06/(BK))$. Since $2l\cdot.06\le.12\sqrt l$, (3) follows.

Let $E_1,E_2$ be the two integrals in (1) multiplied by $t/F$. Suppose $A\ge256$. The estimates (2), (3), $J_r\ge J$, $K_s\ge K$ give exactly the same majorants for $E_2$ and for $E_1$ when $B\ge160$ as in [equations (4)–(5) of the isotropic proof](../axis/interior/bessel/exclusion.md#3-bounds-at-infinity). In particular

$$
|E_2|\le2.2 B/A^{3/2}+4/A,
$$

and for $B\ge160$,

$$
|E_1|\le2.07/\sqrt B+2.7/B+
.334(1.1\log(4B)+1)/\sqrt{AB}.
$$

For clarity, the ratios used there are now $rD(Ah)/H_r(A)$ bounded by $1.04\sqrt h+.58/\sqrt A$, and $sD(Bl)/H_s(B)$ bounded by $1.91/1.74<1.62$. The small $h$ bound $s|\psi_s'|/|H_s|\le2\sqrt B/1.74$ and (3) are unchanged. The sum of the bounds for $B\ge160$ is less than $.35$.

For $1\le B\le160$ put $R(h)=rD(Ah)/H_r(A)$ and $V(h)=s\psi_s'(1-h)/(J_r H_s(B))$. The identity $R=(R'/h-R'')/(4A^2)$ allows integration by parts up to $1-1/A$. The tail and endpoint together cost at most $2/\sqrt{AB}$ as in [the isotropic estimate (6)](../axis/interior/bessel/exclusion.md#3-bounds-at-infinity). This uses (3), $|R'|\le2.07 A\sqrt h$ and $|R|\le1.08$ for $h\ge1-1/A$.

In $V'+V/h$ the coefficient of $V$ is now

$$
-\frac1{1+h}+\frac1h-\frac{4sl}{K_s}
-\frac{2h(1-r)}{J J_r}.
$$

The first three terms have total magnitude at most $1+1/h$ since $4sl/K_s\le2/h$. As in that proof,
$\int_0^1 (1+1/h)\sqrt h\thinspace |V|\thinspace dh\le9$.
The last term contributes at most $2.51/\sqrt{AB}$ to the integral after integration by parts. Indeed (3) gives $|V|\le2.42\sqrt l/(K J_r\sqrt B)$. Use $(1-r)/J_r^2\le1/J$ and $JK=hl(1+h)(1+l)\ge2hl$. This leaves at most

$$
\frac{.518\cdot2.42}{A\sqrt B}
\int_0^{1-1/A} l^{-3/2}\thinspace dh
\le\frac{2.51}{\sqrt{AB}} .
$$

The other term of $V'+V/h$ is bounded by $4B^2s|\psi_s|/(J_r |H_s|)$. By the wave formula and (2),
$s|\psi_s|/|H_s|\le C/(\kappa B^{3/2} K)$ where $C=1.91$ for $B\le8$, $1.802$ otherwise. The integral of $\sqrt h/(JK)$ through $1-1/A$ is at most $\frac12\log(4A)$. Thus

$$
|E_1|+|E_2|\le
\frac{4.51}{\sqrt{AB}}+\frac9A+
\frac{c_0\sqrt B \log(4A)}A+
\frac{2.2 B}{A^{3/2}},
\qquad
c_0=\begin{cases}.64&B\le8,\\
.60&B>8 .\end{cases}
$$

This decreases in $A$ and is convex in $\sqrt B$ on each interval. At $A=256$, the bounds at $B=1,8,160$ are below $.335,.189,.349$, respectively. Hence for all $A\ge256$ we have $|t S/F|<.35<\Lambda(t)$.

## 3. The remaining rectangle

The [finite certificate](certificate.md) proves that $\Lambda(t)F+tS$ in (1) stays nonzero for $1\le B\le A\le256$ with $(r,s)=(1,t)$ or $(t,1)$, $0\le t\le1$. The expression there does not assume either common-value equation. Together with Sections 1 and 2 this proves Proposition 1.

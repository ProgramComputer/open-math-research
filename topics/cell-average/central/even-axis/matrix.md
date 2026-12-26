# The determinant away from the axes

Reduction for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. No Lean or Rocq verification.

The [modified rule](../bend/bend.md) uses three product terms. A direct estimate on all their moments loses a cancellation near the horizontal axis. This note integrates the two low degrees exactly and keeps the remaining data in a two by two matrix. At a common zero the two scalar tests have an especially simple action on matrices of rank one.

## 1. Notation

Use [the horizontal proof](horizontal.md) with even $n=2m\ge4$, $0<t\le1$, $z$ the optimal square level there, $a=1/z$, $b=t/z$, $C_i=(2i+1)(i+1)$, $\delta=z-C_m$, $d=z-tC_m$, and $\zeta=z-C_{m-1}$. Put $D_j=P_{j+1}'$. Work at a common zero $(s,r)$ of $q,B_e$ with $0<s,r<1$ and set $u=\sqrt{1-s^2}$, $v=\sqrt{1-r^2}$. Define

$$
\begin{aligned}
Q&=\delta(z-t)q/t,\qquad G=zB_e,\\
f_0&=D_n+\delta P_n,\qquad f_2=D_{n-2}+\zeta P_{n-2},\\
g(y)&=t y D_n(y)+dP_{n+1}(y),\qquad g_3(y)=hy^3+(1-h)y,\qquad h=5(1-3b)/2.
\end{aligned}
$$

Thus $f_0=zF_n(a,\cdot)$, $f_2=z F_{n-2}(a,\cdot)$ and $g=zF_{n+1}(b,\cdot)$ by the Legendre recurrence. Write

$$
G(x,y)=g(y)-(1-e)y f_0(x)-e g_3(y) f_2(x),
\quad f=(1-e)f_0+e(g_3(r)/r)f_2,\quad \bar f=(1-e)f_0+e f_2.
$$

Here $g(r)=r f(s)$, whereas $G(s,1)=z-\bar f(s)$.

Let $\Delta_s$ denote univariate divided difference at $s$ and put

$$
U(p)=u^2\mu_a(\Delta_s p)-(u^2 Z_0(s)+as)p(s),\qquad
\mathbf X(p)=(u^2p(s),U(p))^{\mathsf T}.
$$

Use $V,\mathbf Y$ for the corresponding operations with $b,r,v$. In each variable we may add a fixed multiple of $P_j$ to every second solution $Z_j$ of the [horizontal proof](horizontal.md), including $Z_0$. The following basic identities hold for even $j$:

$$
U(D_j)=-u^2 Z_{j+1}'(s)+s(1-a c_j),\qquad
U(P_j)=-u^2 Z_j(s)-as,\qquad c_j=(j+1)(j+2)/2 .
\tag{1}
$$

For odd $j$, $U(P_j)=-u^2 Z_j(s)-a$. These follow from the definition and Lemma 3 there. In particular, with $\mathbf X(f)=(X,X')^{\mathsf T}$, $\mathbf Y(g)=(Y,Y')^{\mathsf T}$ (primes label second components),

$$
U(f_0)=-u^2(Z_{n+1}'(s)+\delta Z_n(s)),\qquad
Y'=-v^2(tr Z_{n+1}'(r)+d Z_{n+1}(r)).
$$

Indeed $V(yD_n)=rV(D_n)+v^2\mu_b(D_n)$ and $\mu_b(D_n)=1-bC_m$.

Form $M=(\mathbf X\otimes\mathbf Y)(Q)$, applying the two column operations in their own variables and taking the outer product. Index its rows and columns by 0 and 1. Then $M_{00}=0$.

## 2. Exact integration

**Lemma 1.** At the common zero,

$$
u^2 v^2 z\thinspace \delta(z-t) W_e/t
=\mathcal L(M)+E,\qquad
\mathcal L(M)=\frac{Y'M_{10}-Y M_{11}}{v^2}+\frac{r X'M_{01}}{u^2},
\tag{2}
$$

where $c=1-2h/(3(1-b))+h r^2$, $K=(2n+1)(2n-1)/(n(n-1))$ and

$$
E=(1-b)s\left[
-\delta r^2(1-\bar f(s)/z)+e h\delta r^2 v^2(1-f_2(s)/z)
-e c\zeta K u^2 v^2
\right].
\tag{3}
$$

In particular $E=O(r^2+u^2 v^2)$ for either choice of $e$ in the horizontal proof.

**Proof.** Use [Lemma 4 of the modified rule](../bend/bend.md#3-evaluating-the-weights-using-only-univariate-recurrences), scaling the two polynomials by the specified constants. In the product part after multiplication by $u^2v^2$ we may use $U,V$ in place of $u^2\mu_a\Delta_s,v^2\mu_b\Delta_r$. Indeed, replacing $U$ by $U+\sigma\thinspace \mathrm{ev}_s$ changes the terms involving $\Delta_r g_i$ by cancelling contributions and the remaining terms by a multiple of $Q(s,r)$ or $g(r)-r f(s)$. The change in $V$ also cancels by $Q(s,r)=0$ and the difference in the first numerator of (2).

The terms with both divided differences now give $\mathcal L(M)$. The corner correction is $-(1-b)\delta s(1-\bar f(s)/z)$. For the terms involving $\Delta_r y$ and $\Delta_r g_3$, integrating $Q$ in its second variable gives

$$
\mu_b Q=(1-b)D_n,\qquad
\mu_b(y^2 Q)=(1-b)D_n-\frac23\left(D_n-\frac{\delta}{\zeta}D_{n-2}\right).
$$

Indeed, in the [product reproducer](../axis-even/axis.md#2-computing-the-axis-polynomial), each increment of the endpoint kernel in $y$ integrates to zero except the constant one. On $y^2$ the kernel of order zero returns $(1/3-b)/(1-b)$ and each higher kernel returns 1. Since $Q$ is even in $y$,

$$
\mu_b(Q\Delta_r g_3)=(1-b)\left(cD_n+(1+hr^2-c)\frac{\delta}{\zeta}D_{n-2}\right).
$$

For $[p,l]=U(p)l(s)-p(s)U(l)$, equation (1) gives

$$
\begin{aligned}
[f_0,D_n]&=\delta s(1-f_0(s)/z),\\
[f_2,D_{n-2}]&=\zeta s(1-f_2(s)/z),\\
[f_2,D_n]&=\delta s(1-f_2(s)/z)-\zeta K s u^2 .
\end{aligned}
$$

For the first two lines use $u^2(P_j Z_{j+1}'-Z_j P_{j+1}')=s$ at argument $s$, by the Legendre recurrence and Wronskian. For the last line use $P_{n+1}'-P_{n-1}'=(2n+1)P_n$ and the same identity for $Z$. Then

$$
\begin{aligned}
u^2(P_{n-1}'Z_{n+1}'-Z_{n-1}'P_{n+1}')&=-(2n+1)s,\\
u^2(P_{n-2} Z_{n+1}'-Z_{n-2} P_{n+1}')&=s-K s u^2.
\end{aligned}
$$

The first line follows by $P_{n-1}'=sP_n'-nP_n$. The second uses $P_{n-2}Z_n-Z_{n-2}P_n=-(2n-1)s/(n(n-1))$ from the three-term recurrence. As $\zeta-\delta=2n+1$, these give the claimed bracket. The remaining product terms are therefore

$$
(1-b)v^2\left((1-e)[f_0,D_n]+
e c[f_2,D_n]+e(1+hr^2-c)\frac{\delta}{\zeta}[f_2,D_{n-2}]\right).
$$

Adding the corner correction proves (3). Use $|f_0|,|f_2|\le z$, $e\zeta=O(1)$ and bounded $\delta$ for the estimate.

## 3. What the two tests detect

For any columns $A,C$ consider

$$
P=\mathbf X(f) A^{\mathsf T}+ C\mathbf Y(g)^{\mathsf T}/r,\qquad
L=A_0/v^2+C_0/u^2 .
$$

**Lemma 2.** At a common zero, $P_{00}=v^2 X L$ and $\mathcal L(P)=X'Y'L$.

**Proof.** Since $g(r)=r f(s)$, $Y=rv^2 X/u^2$. Substitute in (2). The terms containing $C_1$ cancel in the first numerator, and those containing $A_1$ cancel between the first and second terms.

In particular we can approximate $M$ by such matrices without controlling $A_1$ or $C_1$. If $L$ stays away from zero and the errors are small on the scales of both tests, (2) forces one of the two waves to have both components small. This is what enables [localization](localize.md).

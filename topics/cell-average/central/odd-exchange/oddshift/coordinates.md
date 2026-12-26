# The two terminal coefficients and the allowed angles

Use the [notation of Theorem 1](README.md). After reflecting a hypothetical triple to the closed first quadrant, the [angular estimate](../angular/uniform.md) supplies $mu<512$, $mv<4096$ after exchange. In particular the coordinates are positive and $b<1025$, $a<8193$, by monotonicity in the first quadrant and $\sin x\ge x-x^3/6$. We use $1\le\sigma\le3$ from Lemma 2 there. Hence $t\le\delta\le3t$.

## 1. Both terminal coefficients

Before any exchange $A_m=1$. We need $V_m/t$ close to one uniformly down to $t=0$. The slope and this coefficient involve *different* sums but their integrals agree by parts.

**Lemma 1.** In the original order,

$$
|\sigma-1/\Lambda(t)|\le(150+60L)\epsilon,\qquad
|V_m/t-1|\le (100+40L)\epsilon.
\tag{1}
$$

**Proof.** Put $x'=2i/N$, $y'=2j/N=1-x'$ for $i,j>0$. These letters denote fractions only in this proof. For $q=2r/N$ let $K_w(q)=(1-wq^2)/2$. The denominators for $C_r,B_r,B_{r-1}$ after scaling by $\epsilon^2$ are respectively

$$
\begin{aligned}
C_w(q)&=\epsilon^2(z-w C_r)=K_w(q)+\epsilon(1-wq)/2+\delta\epsilon^2,\\
B_w^+(q)&=\epsilon^2(z-w B_r)=K_w(q)+\epsilon(1-3wq)/2+(\delta-w)\epsilon^2,\\
B_w^-(q)&=\epsilon^2(z-w B_{r-1})=K_w(q)+\epsilon(1+wq)/2+\delta\epsilon^2 .
\end{aligned}
$$

For $1\le r<m$ and $0<w\le1$ these ratios satisfy

$$
1\le C_w/K_w\le1+3\epsilon,\quad
1-\epsilon/(1-q)\le B_w^+/K_w\le1+3\epsilon,\quad
1\le B_w^-/K_w\le 1+2\epsilon/(1-q).
\tag{2}
$$

Indeed $K_w\ge2\epsilon(1-\epsilon)$ and $1-wq\le2K_w$. For the lower bound on $B^+$ use $(1+q)/2+(1-3q)/2=1-q\ge2\epsilon$. For $B^-$ use $(1+wq)/(2K_w)\le1/(1-q)$ and $\delta\epsilon^2/K_w\le6\epsilon^2/(1-q)$.

Let $\Sigma_1$ be the interior sum in [the secular equation (12)](../exchange.md#61-spectral-parameter), and $\Sigma_2=S/\sigma$ for $S$ in Section 1 of the same proof. The finite equations read

$$
\sigma=\frac{M}{(z-t)(1-\Sigma_1)},\qquad V_m/t=\sigma\left(\frac{z-t}{z-1}-\Sigma_2\right).
$$

Set $J_1=K_1(x')$, $\widehat K=K_t(y')$. The two summands after division by $2\epsilon$ are

$$
\frac{t(1+\epsilon+2\delta\epsilon^2)(y'+\epsilon/2)x'(x'+\epsilon)}
{4 C_1(x') B_t^+(y')B_t^-(y')},\qquad
\frac{t(1+\epsilon+2(\delta-t)\epsilon^2)(x'+\epsilon/2)y'(y'+\epsilon)}
{4 C_t(y') B_1^+(x')B_1^-(x')}.
$$

Their unshifted versions are $\sigma_1=t y'(x')^2/(4J_1 \widehat K^2)$ and $\sigma_2=t x'(y')^2/(4J_1^2 \widehat K)$. By (2) the ratios differ from one by at most

$$
\epsilon(8+5/x'+1/y'),\qquad \epsilon(8+5/y'+1/x')
$$

respectively. For example in the first ratio use $(1+\epsilon/x')/(1-\epsilon/x')\le1+4\epsilon/x'$ and $1+\epsilon/(2y')\le1.25$ for the upper bound. Discard the numerator increases and use $1/(1+d)\ge1-d$ for the lower bound.

The integrals of both $\sigma_i$ equal $1-\Lambda(t)$. Indeed $\sigma_2=2t x'/((1+x')^2(1-t(y')^2))$. For equality integrate by parts in the product of $(x')^2/(1-(x')^2)$ with $(y')^2/(1-t(y')^2)$, which vanishes at both ends. Each integrand is a product of two monotone factors in $[0,1]$. For $\sigma_2$ these are $2t/((1+x')^2(1+y'))$ and $(1-(y')^2)/(1-t(y')^2)$. For $\sigma_1$ use $2t/((1+y')^2(1+x'))$ and the square of the latter ratio. Hence the total variation of either product is at most two. The centered intervals of width $2\epsilon$ omit length $2\epsilon$. Summing their variation bounds and using $2\epsilon\sum 1/x'=2\epsilon\sum 1/y'\le L$ gives

$$
|1-\Sigma_i-\Lambda(t)|\le(14+6L)\epsilon.
$$

Now $1-\Sigma_i>.357$, $|M/(z-t)-1|\le6\epsilon^2$ and $|(z-t)/(z-1)-1|\le2\epsilon^2$. This gives the first bound in (1). For the second use $\sigma\le3$ and $|\Sigma_1-\Sigma_2|\le2(14+6L)\epsilon$. $\square$

## 2. A lower bound for both angles

For $Z=X,Y$ put $D_Z=z/w_Z-M$, with $w_Z$ the corresponding axis weight. In the notation of the [exchange proof](../exchange.md), let $F_X=A_m,F_Y=V_m$ and define

$$
r_Z=D_Z-\ell_Z/F_Z,\qquad
\xi_Z=\frac{r_Z}{N+D_Z},
$$

where $\ell_X,\ell_Y$ denote the coefficients $\ell_x,\ell_y$ there. On the plain axis $F_Z=1$, $r_Z=\delta$. On the modified axis $F_Z=V_m$ in the original order and $r_Z=\gamma/((z-1)F_Z)$ by the terminal identity. Consequently $0\le w_Z r_Z\le3.01$ by (1). Since $w_Z(N+D_Z)\ge N$, $0\le\xi_Z\le3.01\epsilon$.

**Lemma 2.** At a joint node in the localized region, $a,b>1$.

**Proof.** Use the original order temporarily. By [the exchange identity (2)](../exchange.md#2-exchange-and-the-squared-determinant), the terminal quantities

$$
F_Z(1-\xi_Z)(S_m+D_Zp_m)
$$

on the two axes differ by at most the absolute sum of the inner terms $R_i W_i U_j$. Indeed $W_m=(S_m+D_Xp_m)/(N+D_X)$ and similarly on the other axis. The coefficient estimate of [angular Lemma 2](../angular/uniform.md#1-coefficients-and-choice-of-projection) gives $|R_i|\le16\epsilon/\min(x',y')$ in the original order, since $A_\ast/\mathcal N^2\le1$ there. The same bound persists after exchange by reflection of the indices. The positive Legendre coefficients give $|W_i|\le W_i(1)\le1.01/y'$ and $|U_j|\le1.01/x'$ by (2). Thus the absolute sum is below $34N$ since $\sum_i 1/(x'y')^2\le 2N^2$, by $1/(x'y')=1/x'+1/y'$ and $\sum i^{-2}\le2$.

On dividing by $M$, the two terminal quantities therefore give values within $.001$ of one another for

$$
S_m/M\quad\text{on the original first axis},\qquad
t S_m/M+(1-t)p_m\quad\text{on the original second axis}.
$$

In fact $|S_m|\le M$, $|p_m|\le1$ and $w_ZD_Z=(1-w_Z)M+\delta$. The change in replacing each normalized terminal quantity by its displayed version is at most $2(105+40L)\epsilon$, by (1) and the bound on $\xi_Z$.

At angle $c\le1$ both $S_m/M$ and $p_m$ exceed $.749$. Indeed $S_m$ has nonnegative Legendre coefficients summing to $M$, and each Legendre polynomial through degree $N$ is at least $1-M(1-\cos(c/N))$ by its derivative expansion. For $c\ge1.95$ both absolute values are below $.73$. For $p_m$ use the [even energy estimate](../../axis/finite/tail.md#1-coefficients-and-wave-bounds) giving $.8/\sqrt{N\sin(c/N)}$. For the derivative, differentiating the [Laplace formula](../../explicit/compact/analytic.md#2-legendre-solutions-with-a-complex-index) in the angle and applying Cauchy–Schwarz gives

$$
|\sin(c/N) P_N'(\cos(c/N))/N|
\le\sqrt{(1+\sin^2(c/N))/2}<.708 .
$$

Here $N\sin(c/N)>1.949$ for the indicated angles through $8193$. Thus if either angle is at most one, both are below $1.95$. But then every Legendre polynomial through degree $N$ is strictly positive by $1-M(1-\cos(1.95/N))>0$. So the original row $P$ in (1) of the exchange proof is positive, a contradiction. $\square$

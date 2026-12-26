# Comparing the backward transfers

Use [the radial notation](README.md). All norms are Euclidean or their induced matrix norms. Fix $1\le c\le513$ and put $\theta=c\epsilon$, $w=\sin\theta$, $W=Nw$. Write $R_\theta$ for rotation by $\theta$ and $D(x,y)=\mathrm{diag}(1,x/y)$ for $0\le x\le y$ with $y>0$. At $x=k\epsilon$ let $T_c^N(x)$ take the terminal state at $N$ to the state at $k$ by the [Legendre recurrence](../transfer.md#1-propagation). Its step from $j$ to $j-1$ is $D(j-1,j)R_\theta$. At zero we use this recurrence as the definition.

## 1. A symmetric step

**Lemma 1.** Both $T_c^N(x)$ and $T_c(x)$ are contractions. For $k\ge3$,

$$
\Vert T_c^N(x)-T_c(x)\Vert \le 1.07\theta.
\tag{1}
$$

For the regular solution put $V_k=(P_k(\cos\theta), wP_k'(\cos\theta)/k)$ for $k\ge1$. Then

$$
|V_k-(p_c(x),q_c(x))|
\le\theta\min(.68,1.2/\sqrt{cx}).
\tag{2}
$$

**Proof.** In the continuum $(H^2+Q^2)'=2Q^2/x$, so the transfer is contractive towards zero. The limit at zero exists since $H'$ is bounded and $(Q/x)'=-c H/x$, hence $Q(0)=0$. The regular solution exists by the power series, and $p_c H-q_c Q$ is constant. Consequently the first row of the transfer from $x$ to zero is $(p_c(x),-q_c(x))$. The corresponding discrete row is $(V_{k,1},-V_{k,2})$ by the Legendre recurrence, starting at degree one with $(\cos\theta,-w)$.

Conjugate every discrete step by the same rotation of angle $\theta/2$. The resulting step is $R_{\theta/2}D(j-1,j)R_{\theta/2}$. Its error against the exact continuum step from $j\epsilon$ to $(j-1)\epsilon$, for $j\ge2$, is at most

$$
\frac{\theta}{6j(j-1)}+\frac{.501\theta^2}{j}.
\tag{3}
$$

At $j=1$ the second term alone bounds the error in the first row.

To see this, rescale time to an interval of length one and expand the exact step by variation of constants around the pure contraction $D$. Each insertion is $\theta R_{\pi/2}$ with the diagonal contractions between insertions. Explicitly the term of order $k$ is the integral over $j-1<y_1<\cdots<y_k<j$ of

$$
\theta^k D(j-1,y_1)R_{\pi/2}D(y_1,y_2)\cdots R_{\pi/2}D(y_k,j).
$$

The norm bound $\theta^k/k!$ proves convergence and also justifies the endpoint by passage to a limit. Each product is a signed permutation with its two nonzero positions multiplied by numbers in $[(j-1)/j,1]$. Indeed the factors along each path use a subset of the diagonal ratios whose full product is $(j-1)/j$. The power series of the symmetric step has the same property, with the same permutation and signs at each order and positive scalar weights summing to $\theta^k/k!$. Thus the difference through orders $k\ge2$ costs at most $(\exp(\theta)-1-\theta)/j\le.501\theta^2/j$.

The first-order entries of the exact step are the averages of $-y/j$ and $(j-1)/y$ over this unit interval, times $\theta$. The symmetric step uses the two endpoint averages. The top entry is exact, also at $j=1$. The bottom error divided by $\theta$ for $j\ge2$ is

$$
1-\frac1{2j}-(j-1)\log(j/(j-1))
=\sum_{k\ge2}\frac{j^{-k}}{k(k+1)}
\le\frac1{6j(j-1)} .
$$

This proves (3).

Telescope the difference between products using contraction. For (1) the two terminal half rotations cost at most $\theta$, the first term of (3) sums to at most $\theta/(6k)$, and the remaining error is at most $.501\theta^2(1+L)$. Here and below $\theta\le513/N$ and $(1+L)/N$ decreases for $N\ge2^{20}$.

For (2) compare the first rows from $k$ to zero. The discrete product before conjugation has zero second row. Undoing conjugation in the first row thus costs at most $(\theta/2+\theta^2/8)|V_k|$. Use the first-row estimate at $j=1$ and (3) elsewhere. This gives $.68\theta$ since $|V_k|\le1$.

To obtain the weighted improvement, multiply costs by $\sqrt{cx}/\theta$. By [the regular transfer estimate](../transfer.md#2-the-usual-solutions) we have $\sqrt{cx}|V_k|\le1.41$ since $W/c\ge1-.043\epsilon$. The rotations therefore cost at most $.706$ and the quadratic errors at most $.501\theta(1+L)\sqrt{513}<.085$. In the telescoping product put the discrete factors on the side from $k$ to $j$. The [sharper transfer estimate (2)](../sharpen/mixed.md#1-transfer-and-derivative-estimates) gives a norm bound $\sqrt{j/k}+1.83/\sqrt{kw}$, unchanged by conjugation. Consequently the first-order errors cost at most

$$
\frac16\left(\sqrt\theta\sum_{j=2}^\infty\frac{\sqrt j}{j(j-1)}+1.831\right)<.322,
$$

using $\sum_{j\ge2}\sqrt j/(j(j-1))\le3\sqrt2$. This proves (2). $\square$

**Corollary 2.** In the continuum, for a terminal vector of norm one,

$$
|Q(x)|\le2.5\sqrt x,\qquad
|Q(x)|/x\le1.83\sqrt c(1+\log(1/x)).
\tag{4}
$$

Also $|(p_c(x),q_c(x))|\le\min(1,1.41/\sqrt{cx})$. These bounds follow by passing to the limit in [the discrete estimates](../transfer.md) using Lemma 1 for sequences of mesh points tending to $x>0$. For the second inequality, when $cx\ge1$ the norm is at most $\sqrt{3x}$ by discrete transfer (2) and continuity. Below that point use contraction from $1/c$ and integrate $(Q/x)'=-cH/x$.

## 2. The terminal vectors

Let $L_N^2=t^2r^2+(d v/N)^2$, $v=\sin(B/N)$, $u=\sin(A/N)$, and let $\beta$ be as in [the projection](../projection.md). Define

$$
U_N=\frac{r}{L_N^2}(tr,d v/N),\quad
n_N=(tr,d v/N)/L_N,\quad n_\ast=(t,d_\ast)/L_\ast.
$$

Replace $U$ by $U_N$ in the table of the radial integral to obtain $R_N,C_N$. For $E$ take instead

$$
E_N=\begin{cases}
\displaystyle\frac b{Nv}\thinspace \beta L_N R_{\pi/2} n_N&\text{first order},\\
\displaystyle\frac b{Nu}\thinspace p(-s M_f u/N,X)&\text{second order}.
\end{cases}
\tag{5}
$$

These are exactly the terminal states of $\mathcal A,\mathcal C$ and $b\mathcal B/N^2$ in the projection. Here and in (5), $b$ is the column angle. Let $M_A,M_C$ be one for the unmodified vector $(1,0)$ and $\sqrt{1+4/B^2}$ for the vector $U$. At most one exceeds one, both are below $2.24$, and $M_A a,M_A b,M_C b\le514$, $M_A\sqrt b,M_C\sqrt b\le23$ by $1\le b\le a\le513$.

**Lemma 3.** For either $V=R,C$ use the corresponding bound $M=M_A,M_C$. Then

$$
|V|\le M,\quad |V_N|\le1.001 M,\quad |V_N-V|\le1.2 M\epsilon,\qquad
|E_N|,|E|\le\eta=\min(1.01,1.42/\sqrt b).
$$

At mesh points $x=k\epsilon$, $k\ge3$,

$$
\begin{aligned}
|T_c^N(x)V_N-T_c(x)V|&\le M(1.07c+1.2)\epsilon,\\
|T_b^N(x)E_N-T_b(x)E|&\le5.5\sqrt b\thinspace \epsilon .
\end{aligned}
\tag{6}
$$

**Proof.** The explicit formulas of [the projection](../projection.md) and [the bend](../../effective-even/horizontal.md#1-coefficients) yield

$$
|X-1|\le 2\delta\epsilon^2,\qquad
|M_f/\delta-1|\le .4\epsilon,\qquad
1\le \rho d/\delta\le1+2\epsilon^2 .
\tag{7}
$$

Indeed $e\zeta K_{\mathrm{bend}}/\delta\le1.501$, $e\le.189\delta\epsilon$, $u,v\le513\epsilon$, and $513^2\epsilon<.252$. Use the expression for $X$ in [the scalar estimates](../sharpen/README.md#1-scalar-estimates) with $X_0=1+\delta u^2/N$. Here $K_{\mathrm{bend}}$ is the coefficient in the effective bend, distinct from the function $K(l)$.

The length $L_\ast$ is at least $1/\sqrt{1+4/B^2}$ by minimizing its square in $t$. Also

$$
d v/N=d_\ast(1+\epsilon)\frac{\sin(B\epsilon)}{B\epsilon}+\delta v\epsilon .
$$

The relative error of the first term against $d_\ast$ is at most $\epsilon$ (both vanish when $t=1$). The additive term is at most $.007\epsilon L_\ast$ and $|r-1|\le.126\epsilon$. Thus the vector $(tr,d v/N)$ differs from $(t,d_\ast)$ by at most $1.007\epsilon L_\ast$. It follows that $|n_N-n_\ast|\le1.01\epsilon$ by expanding the squared difference. Inversion $z\mapsto z/|z|^2$ divides the distance between two vectors by the product of their lengths, proving the bounds on $V_N$. The first estimate in (6) follows by (1) applied to $V$.

For the first order $\beta L_N$ is the scalar product of $n_N$ with $(P_N(r),-vP_N'(r)/N)$, and $\beta_\ast L_\ast$ uses the regular radial vector with the same sign change. In the second order use $p$ and $p_A(1)$. The regular bounds and $0\le c/W-1\le.043\epsilon$ give $\eta$ in both cases. By (2), (5), (7) and the two possible changes of direction $n_N-n_\ast$,

$$
|E_N-E|\le(1.2\sqrt b+2.5\eta)\epsilon .
$$

In the second order $|sM_f u/N|\le .003\epsilon$. Adding the transfer error $1.07 b\eta\epsilon$ gives (6). $\square$

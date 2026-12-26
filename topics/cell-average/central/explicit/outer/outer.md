# Confining the even obstruction to two short arcs

Supporting result for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/review.md) passed. No Lean or Rocq verification.

**Proposition 1.** Let $n=2m$, $128\le m\le4729$, $N=2m+1$, $0<t\le1$. Consider the [effective bend](../../effective-even/horizontal.md). At any obstruction $Q=G=W_e=0$ in $0<s,r<1$, both $N\sqrt{1-s^2}$ and $N\sqrt{1-r^2}$ lie strictly between 1 and 220.

The [horizontal argument](../phase/horizontal.md) gives $r>1/2$. We use the [projection identity](../projection.md) in the order with the larger sine in the row. Lemma 2 below bounds the leading part from below. To control the other two sums we keep their common column vector. Its two terminal directions are close to perpendicular, so their combined cost involves a Euclidean norm. When the column sine is much smaller than the row sine, we instead sum the row derivative by parts on a long initial segment. A scalar interval check chooses the better estimate.

Use the notation of the projection. Write $u=\sqrt{1-s^2}$, $v=\sqrt{1-r^2}$, $R=N\max(u,v)$ and $S=N\min(u,v)$. Put $w=R/N$, $b_0=S/N$. We will use

$$
C_i=(2i+1)(i+1),\quad M=C_m,\quad
z=M+\delta,\quad d=z-tM,\quad
l=\frac{z-t}{z-1},\quad \rho=\frac{\delta l}d .
$$

For the lower bound $S>1$ use [Lemma 1 of the small-weight argument](../sharpen/small.md). Here are the details of the change in its cutoff. The positivity argument for $R\le2$ still applies. For $N\ge257$ use [Section 1 of the horizontal estimate](../phase/horizontal.md) to get $\delta\le5.74$, $.987<X<1.048$ and $|M_f|\le3.26\delta<19$. The estimate on $X$ there applies directly when $1-hv^2\le0$. Otherwise the bracket $1-u^2-n/(2n+1)$ in that formula is at least $-1/2$, so $X\ge 1-ehv^2(1+\delta/N)+(1-1.501/2)u^2\delta/N>.987$. In both cases the bracket has magnitude below $.501$, giving $X<1.048$. The lower bound $.74$ for the Legendre polynomials at radius at most one holds since $1-(1+1/N)/(2(1+\sqrt{1-1/N^2}))>.74$. The normalized term $|sP_N(s)M_f|/M$ is below $.001$. Thus $F/M>.729$ at $Nu\le1$, while $|F|/M<.677$ at $Nu>2$. For $g(r)/(rM)$ the lower bound $.74$ and absolute upper bound $.65$ in the two ranges of $Nv$ still hold. For the upper bound use $v>.43$ at $r<.9$, hence $|P_N(r)|/r<1.6/\sqrt{.43N}<.16$ there. As $F=g(r)/r$, this proves $S>1$.

For the rest of the argument suppose $R\ge220$.

## 1. Keeping the scale at small weights

**Lemma 2.** In $0=B_0+S_1+S_2$ from the projection, the leading term satisfies

$$
\frac{tB_0}\delta>
\begin{cases}
.280 & m<512,\\
.289 & m\ge512.
\end{cases}
$$

**Proof.** We give the changes to [the earlier leading estimates](../sharpen/README.md#2-leading-terms-above-the-horizontal-band). Multiplying by $t$ is useful because the terminal state of $tJ$ is a contraction even at small weights.

Divide the [secular equation](../../even-axis/horizontal.md#1-the-two-competing-oscillations) by $t$. The interior terms sum to less than $.6515$ by [the integer check](../phase/horizontal.md#1-scale-and-leading-terms), since they decrease in $z$ and increase in $t$. The terms at $j=0,m$ are $M/((z-1)d)$ and $z(4m+1)/((z-t)\zeta\delta)$, respectively. They are at most $(1+2/N^2)/d$ and $(1+2/N^2)/\delta$. Hence $t(1+\rho)/\delta>(1-.6515t)/(1+2/N^2)>.3484$. With $L^2=t^2r^2+d^2v^2/N^2$, $x=dv/(trN)$ and $U=\rho Xtr^2/L^2$, we get

$$
t(1+U)/\delta>.3484-3/N .
$$

Indeed $1-X\le2\delta/N$ from the [scalar formula](../sharpen/README.md#1-scalar-estimates), using $e\le.189\delta/N$, $e\zeta K/\delta\le1.501$ and $K\ge4$. For $t<.9$ use $\rho<\delta/N$. Otherwise use $x^2/(1+x^2)\le x/2$ and $\rho x/2\le\delta/N$.

For the other terms use the earlier estimates (4)–(6) at the scale $t/\delta$. In particular for $V=Nv\ge1$,

$$
t|\beta|\le \min(1,.8\tau(V)/\sqrt V)/r,\qquad
t|J(1)|\le1.83/\sqrt V,\qquad
\tau(y)=\sqrt{1+2/(2y-1)}.
$$

These follow from $tr\le L$ and backward transfer. We detail the costs below to track the smaller order cutoff.

* In the second order $V=R$. Here $lt|\beta|\le1.61/\sqrt R$. The loss from $1+U$ in units of $\delta/t$ is at most $(4.04+.51+3.33)/R$. Indeed use (4) there with $|A|\le2$, $1-c_0=\delta/\zeta$ with $1/\zeta\le.51/N$, and (5) there with $|p|u^2\le.8/\sqrt N$. The last coefficient is bounded by $.8\cdot1.5\cdot1.501\cdot1.83$.
* In the first order $V=S$. Write $T=d+(2N-1)t$ and $D=(2N-1)v^2(t+d/N)/T\le2v^2$. Use equation (6) there. The last term after scaling costs at most $.53/N$ by $T\ge 2N-1$, $X<1.048$ and contraction of $tJ$. For $v>1/2$, $S>N/2$, $lt|\beta|\le1.62/\sqrt S$, $|M_f|/\delta\le2.32$ and $|1-D-a-Au^2|\le1.39$. The last two follow from $v^2<.75$ and $-.376\le A\le1.501-2.5v^2$, as in the earlier estimate. Thus the loss is at most

$$
\frac{1.62\cdot2\cdot1.254+.53}R+
\frac{.8(1.62\cdot1.39+2.32\cdot1.83)}{\sqrt{RS}}
<\frac{4.8}R+\frac{5.5}{\sqrt{RS}} .
$$

* For $v\le1/2$ in the first order, $|M_f|\le\delta$ and $|1-D-a-Au^2|\le1$ by the same scalar formulas. If $S\ge16$, then $lt|\beta|\le.97/\sqrt S$. This gives a loss below $3.1/R+2.4/\sqrt{RS}$.
* For $S<16$ in the first order use $v<1/16$, $t/L\le1/r<1.003$ and the previous cancellation in (6). In detail $J(1)=r^2\beta-rv^2\gamma$ and $|l(1-D-a-Au^2)-r^2 M_f/\delta|\le6v^2+6/N^2$ by that calculation. The same energy bound gives

$$
tv^2|\gamma|\le1.003\left(v+\frac{1.254(2S^{3/2}+\sqrt S)}{N^2}\right)<.066 .
$$

Hence the loss is at most

$$
\frac{1.004\cdot2v^2\cdot1.254}{\sqrt N}
+\frac{.8}{\sqrt R}\left(1.003(6v^2+6/N^2)+.066\right)+\frac{.53}N<.009 .
$$

All four losses are below $.056$ at $N\ge257$, $R\ge220$ since the third bound is at most $3.1/220+2.4/\sqrt{3520}$ and the second is below $4.8/220+5.5/\sqrt{220\cdot128.5}$. The lower bound $.3484-3/N-.056$ suffices at $N\ge257$ and $N\ge1025$ respectively. $\square$

## 2. Two bounds on the mixed terms

**Lemma 3.** For $R\ge220$, $1\le S\le R$ and the orders in Proposition 1, the quantity $t|S_1+S_2|/\delta$ is less than $.280$ for $m<512$ and less than $.289$ for $m\ge512$.

**Proof.** Let $1\le i<m$, $j=m-i$, $k=2i+1$ and $g_j=M-C_j$. Set

$$
c_i=\frac{(M+6)(4j+1)}{g_i g_{j-1}},\qquad
A_i=c_i\frac{k(k+1)}{2k+1},\qquad
E=\min(1,.8\tau(S)/\sqrt S),\qquad \eta=1.051 E.
$$

Then $a_i/\delta\le c_i$ for the projection coefficients. Use the following bounds from [the transfer estimates](../sharpen/mixed.md#1-transfer-and-derivative-estimates) and [backward transfer (2)](../transfer.md#1-propagation). With unit terminal norm at degree $N$, the norm at degree $k$ on an axis of radius $y\ge1$ is at most

$$
T(k,y)=\min\left(1,\sqrt{\begin{cases}
10/(3y)&ky<N,\\
(k/N)(1+2N/((2k+1)y-N))&ky\ge N .
\end{cases}}\right)
$$

Indeed when $ky<N$ contract from $\lceil N/y\rceil$ as in the cited estimate. The function is nonincreasing in $y$, since at $ky=N$ the second radicand is at most $3/y$. Write

$$
D_i=\min(C_i,.91\sqrt{k+1}(N/R)^{3/2}),\quad
p_i=\tau(R)\sqrt{N/(2i)}/R,\quad
F_j=1/(2j)+1/(2j-1).
$$

Here $D_i$ bounds the row derivative $|P_k'|$ and $p_i$ bounds the underlying even solution at degree $2i$ for any unit row terminal.

In the column, the functional on a unit terminal sending it to $(N/b_0)W_j^\flat$ has norm at most

$$
Z_j=\tau(S)\sqrt{N/(2j)}+
\frac{N^2}{Sg_j}T(2j+1,S).
$$

This follows by applying the solution and transfer bounds separately to $b_0^2p_{2j}+\alpha h_{2j+1}/(z-\alpha C_j)$ in projection (3). For the special column $\mathcal B$ of [the projection table](../projection.md#3-transfer-of-the-mixed-terms) we also use

$$
|\mathcal B(W_j)|\le\eta Y_j,\qquad
Y_j=\min\left(Z_j,S\left(\frac2N+
\sum_{l=j+1}^m F_l T(2l-1,S)\right)\right).
$$

To see this, its terminal norm is at most $(N/b_0)\eta$ since $|\beta|L\le E$ in the first order and $|P_N(s)|\le E$, $\sqrt{X^2+(suM_f/N)^2}<1.05$ in the second. The [endpoint estimate](../sharpen/mixed.md#2-column-estimates) is $|\mathcal B(W_m)|\le 2b_0\eta$ using $r>1/2$ and $\delta\le5.74$. Apply the same backward difference (4), including the first step from $m$ to $m-1$.

**Direct bound.** Set

$$
x_i=\eta T(k,R),\qquad y_i=1.051 S D_i/N^2 .
$$

The contribution at $i$ to the absolute cost in the lemma is at most

$$
B_i=c_i\min\left(x_iY_j+y_iZ_j,\quad
Z_j\sqrt{x_i^2+y_i^2+.1 x_i y_i}\right).
$$

For the first bound use $t\le1$ on $H$ and absorb $t$ into $J$ wherever it occurs. The scaled row for the first sum has terminal norm at most one. The coefficient in the second satisfies $|b_1|\le1.048$. The reciprocal column scaling is $b_0/N=S/N^2$. For the second bound apply the same column functional to the **sum** of the terminal vectors. In the first order the vectors for $\mathcal B$ and $J$ in the projection table are perpendicular. In the second order the absolute cosine between the vectors for $\mathcal B$ and $H$ is at most $|suM_f|/(NX)<.05$, since $su\le1/2$. Zero vectors require only the separate norm bounds.

**Partial summation.** Put $q=m-\lfloor(m+75)/150\rfloor$. This keeps the last few terms separate, where the backward estimate at small column degree is expensive. An alternative upper bound is

$$
\begin{aligned}
&\sum_{i>q}B_i+\sum_{i=1}^q c_i y_i Z_j\\
&\quad+\eta\left(A_1p_1Y_{m-1}+A_qp_{q+1}Y_{m-q}
+\sum_{i=1}^{q-1}p_{i+1}
\left(A_i(1/j+1/i)Y_j+
A_{i+1} S F_j T(2j-1,S)\right)\right).
\end{aligned}
$$

Throughout the sums $j=m-i$. This is [the row difference formula](../sharpen/mixed.md#3-exact-row-difference-and-summation) applied through $q$. In that formula use the **actual** derivative coefficients $(a_i/\delta)k(k+1)/(2k+1)$ for the difference. Apply (6) there, which uses $0<\alpha,\alpha'\le1$ and $z>M$, before majorizing each coefficient by $A_i$. The two endpoints use the bounds on the underlying row solutions at $2$ and $2q+2$. The column error at the step $j\to j-1$ costs at most $\eta S F_j T(2j-1,S)$ by the same difference used to bound $Y_j$.

**Interval calculation.** For each $m$, [outer.cpp](outer.cpp) covers $[1,N]$ by intervals $[s_0,s_1]$ on the mesh $1/1000$. In decreasing factors take $S=s_0$ and $R=\max(220,s_0)$. In the numerators of $y_i$, the difference bound and the recurrence part of $Y_j$ take $S=s_1$. These are the only increasing occurrences. The program compares the smaller of the two upper bounds with the required threshold, bisecting if necessary. The direct bound is $\sum_i B_i$. The row data are constant until $s_0$ reaches 220, after which the program recomputes them on every interval.

All stored upper estimates are multiples of $10^{-9}$. Each operation on positive quantities rounds up, with exact denominators except for the lower square root in $E$. Denominators involving the mesh are exact because 1000 divides $10^9$. The test of $ky<N$ uses exact integers. The initial floating-point square root is corrected by integer comparisons to enclose the exact root between consecutive mesh points. All stored values are range-checked. Products of two nonnegative signed 64-bit values plus a rounding unit fit in signed 128 bits. The largest unwrapped product in the transfer denominator is bounded by $(2N+1)N\cdot10^9<2\cdot10^{17}$. The programs use no sampled roots of the node equations.

The two loops accepted 12,572 and 193,149 intervals. The largest computed bounds were $.279999762$ and $.288999895$. The interval loop refines only when the threshold is missed, so a successful upper bound can approach its threshold arbitrarily closely. Neither decimal is an estimate of a true extremum. $\square$

**Proof of Proposition 1.** By Lemmas 2 and 3, $t(B_0+S_1+S_2)/\delta>0$. This contradicts the projection identity and proves the upper radius bound. $\square$

## Reproduction

Use a C++17 compiler supporting signed 128-bit integers. Keep assertions enabled. Run here.

~~~sh
clang++ -O3 -std=c++17 outer.cpp -o /tmp/even-outer
/tmp/even-outer
~~~

Expect the two rows above, with the worst intervals in units of $1/1000$. Progress on standard error identifies the current value of $m$. This checks the mixed upper bounds. For the secular estimate run [the horizontal checks](../phase/horizontal.md#6-reproduction-and-arithmetic) as well.

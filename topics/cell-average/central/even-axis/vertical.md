# The remaining axis in even half degree

Companion to the [horizontal axis proof](horizontal.md) for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq coverage.

**Theorem.** In the notation of [Theorem 1](horizontal.md), $q(0,r)$ and $B_e(0,r)$ have no common zero on $[-1,1]$ for all sufficiently large even $n$, uniformly for $0<t\le1$. Thus no determinant test is needed on this axis.

**Idea.** We have chosen the larger face weight in the $x$ direction, so at $x=0$ a constant term competes with a derivative wave in $y$. The auxiliary equation makes the derivative term nearly nonnegative. This observation alone is insufficient near $|r|=1$, where even the lower waves can be large. Two differences in the degree index make the remaining terms small uniformly.

Use $C_j,\delta,d,\rho,\xi_j,l_j,N_j,\lambda_j$ from the horizontal proof and write $D_{2k}=P_{2k+1}'$. By symmetry take $0\le r\le1$. The scalar equation in [Lemma 2](horizontal.md#1-the-two-competing-oscillations) also gives $\delta=O(t)$ uniformly. Indeed it suffices to consider $t\to0$ since $\delta$ is bounded. The interior terms then sum to $O(t)$ by the same bound with its numerator factor retained. The $j=0$ term is $O(t)$, and the last term is $O(t/\delta)$. Their sum is 1, giving the assertion. In particular $\rho d/t$ is bounded.

## 1. What the auxiliary equation gives

Write $N=n+1$. The identity $P_n'=rP_{n+1}'-(n+1)P_{n+1}$ gives

$$
zF_{n+1}(b,r)=dP_N(r)+trD_n(r).
$$

At zero, $z F_n(a,0)=\xi_m(1+\delta/N)$ and $z F_{n-2}(a,0)=O(|\xi_m|)$ since $z-C_{m-1}=O(n)$. Also $F_3(b,r)/r$ is a uniformly bounded polynomial. Thus at $B_e(0,r)=0$ with $r>0$,

$$
t\frac{D_n(r)}{\xi_m}=1+O(1/n)-d\frac{P_N(r)}{r\xi_m}.
\tag{1}
$$

## 2. The remainder of the kernel

Normalize $q(0,r)$ by taking $\delta(z-t)R(0,r)/(z^2\xi_m)$ with the endpoint reproducer $R$ in the [kernel expansion](../axis-even/axis.md#2-computing-the-axis-polynomial). Denote this normalization by $V(r)$. In the expansion $\sum_j \Delta U_j(a,0)U_{m-j}(b,r)$ we obtain

$$
V(r)=1+O(1/n)+\rho D_n(r)/\xi_m
+(-1)^m\sum_{j=1}^{m-1}(-1)^j b_j D_{n-2j}(r),
\tag{2}
$$

where

$$
b_j=\frac{\delta(z-t)}{l_m(z-t C_{m-j})}
\left(\frac{l_j}{z-C_j}+\frac{l_{j-1}}{z-C_{j-1}}\right).
$$

Indeed $j=0$ contributes the displayed top derivative, and the two terms at $j=m$ contribute $1$ and $O(1/n)$, respectively. All $D_{2k}(0)=\xi_k$, so $V(0)>0$ directly from the expansion.

**Lemma.** At any root of the auxiliary equation with $r\ge1/2$ the alternating sum in (2) is $o(1)$ uniformly in $r,t$.

**Proof.** Set $k=m-j$, $p_j=\min(j,k)$. In the first half $j\le m/2$,

$$
b_j\le K\frac{\delta\sqrt j}{\sqrt n(d+nj)}
\le K\frac{\delta}{n^{3/2}\sqrt j}.
\tag{3}
$$

In fact $z-t C_{m-j}=d+t(M-C_{m-j})\asymp d+nj$. For $t<1/2$ use $d\ge M/2$, and otherwise use $M-C_{m-j}\asymp nj$. In the second half $b_j\le K\delta/(nk)$ since $z-C_j\ge2mk$.

Use forward differences $\Delta v_j=v_{j+1}-v_j$ and extend $b_j$ by zero beyond its range. For $1\le j\le m-3$,

$$
|\Delta b_j|\le K b_j/p_j,\qquad
|\Delta^2 b_j|\le K b_j/p_j^2 .
\tag{4}
$$

To see this, adjacent values of each positive factor have bounded ratios. For $l_j$ use $l_{j+1}/l_j=1+1/(2j+2)$, whose first difference is $O(1/j^2)$. For each denominator the first and second differences are $O(n)$ and $O(1)$, and the denominator is at least a constant times $np_j$. Thus the relative differences have sizes $O(1/p_j)$ and $O(1/p_j^2)$ also for reciprocals, by differencing $1/v_{j+1}-1/v_j=-\Delta v_j/(v_jv_{j+1})$. Applying the product difference rule proves (4).

Set $Y_j=D_{n-2j}(r)$. The derivative expansion gives $\Delta Y_j=-(4k+1)P_{2k}(r)$, so $|\Delta Y_j|\le Kk$ and $|\Delta^2 Y_j|\le K\sqrt k$. For the latter, use $|P_l(r)-P_{l-2}(r)|\le K/\sqrt l$ for $l\ge2$. Here is a short verification. With $\zeta=r+i\sqrt{1-r^2}\cos v$, $P_l(r)$ is the average of $\zeta^l$ over $0\le v\le\pi$. Summing its generating series gives the average of $(1-w\zeta)^{-1}$, equal to $(1-2rw+w^2)^{-1/2}$ by the substitution $\tan(v/2)$ for small $w$. We have $|1-\zeta^2|\le 2\sqrt{1-r^2}$ and $|\zeta|^2=1-(1-r^2)\sin^2 v$. Bounding the average of $|\zeta|^{l-2}$ by a Gaussian integral on each half using $\sin v\ge2v/\pi$ on the first gives the stated estimate, with small $l$ handled by enlarging $K$.

Extend $b_jY_j$ by zero. Its alternating sum equals one quarter the alternating sum of its second differences, by shifting indices. The interior differences are bounded by

$$
K b_j\left(\frac{|Y_j|}{p_j^2}+\frac{k}{p_j}+\sqrt k\right).
\tag{5}
$$

In the second half use $|Y_j|\le Kk^2$ to sum (5) to $O(n^{-1/2})$. For the first half, $|Y_j|\le |D_n(r)|+Knj$. The $nj$ contribution and the last two terms of (5) sum to $O(n^{-1/2})$ by the second bound in (3). For the remaining term the first bound in (3) gives

$$
K |D_n(r)|\sum_{j\le m/2} b_j/j^2
\le\frac{K\delta |D_n(r)|}{\sqrt n(d+n)}
\le\frac{K\delta}{t}\frac{\sqrt n+d}{\sqrt n(d+n)}
=O(n^{-1/2}),
$$

using (1) and $|P_N|\le1$. Where differences cross either boundary of the support, the first two terms $b_jY_j$ at that end satisfy the same bounds directly. This proves the lemma.

## 3. Conclusion

For $0<r\le1/2$, Lemma 4 of the horizontal proof gives $|D_{2k}(r)|\le K\sqrt{k+1}$. The bounds on $b_j$ now show that the entire mixed sum in (2) is $O(n^{-1/2})$ without cancellation. Thus at any prospective common zero,

$$
0=1+\rho D_n(r)/\xi_m+o(1).
\tag{6}
$$

Suppose such zeros occur for arbitrarily large $n$ and pass to a subsequence with $nr$ converging in $[0,\infty]$. If $nr\to\infty$, then $P_N(r)/(r\xi_m)=o(1)$. For $r\ge1/2$ this follows from $|P_N|\le1$, and for smaller $r$ use $|P_N(r)|\le K/\sqrt n$ from the same integral estimate. Inserting (1) in (6) contradicts bounded $\rho d/t$ and nonnegative $\rho/t$.

Finally suppose $nr\to v<\infty$. Formula (4) of the horizontal proof gives $D_n(r)/\xi_m\to\cos v$ uniformly for bounded $v$. Integrating from 0 gives $P_N(r)/(r\xi_m)\to\sin(v)/v$, with value 1 at zero. Since $0<\rho\le1$, (6) forces $\cos v=-1$ and $\rho\to1$, hence $d$ is bounded and $t\to1$. But (1) would give $-1=1$. This excludes the last possibility.

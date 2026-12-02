# A direct determinant for the two-cycle range

For permutations with minimum cycle length $k$, let $E_{m,k}(t)$ be the strict-excedance enumerator. Lean checks strict interlacing of the complete reduced root lists and weak interlacing after restoring zero for the adjacent rows with $251\le n<10000$, $k\ge8$, and $2k\le n\le3k-2$. Among the pairs in the cutoff-1000 finite criterion, this range contains 493,334 pairs. The repository's [written two-cycle theorem](../../two-cycle-band.md) proves interlacing using a derivative estimate. The argument here uses the original successor directly. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

Fix $0<\theta\le\pi/2$ with $n\sin^2\theta\ge6/5$. Put $S=\sin\theta$, $r=\pi/S$, $t=-\exp(-r\cos\theta)$, and

$$
G_m=\frac{r^m E_{m,k}(t)}{2(m-1)!(1-t)^m},\qquad
A_m=\mathrm{Re}\sum_{p=1,3,5,\ldots}(\cos\theta+ipS)^{-m}.
$$

Write $L(x,y)=(\sin((n+1)\theta)x-\sin(n\theta)y)/S$. Bowen Zuo's scaled cycle formula, followed by reflecting the two possible cycle lengths, gives

$$
G_m=A_m+\sum_{a=k}^{m-k}\frac{2}{a}A_a A_{m-a}
$$

for both sizes $m=n,n+1$. In $L(G_n,G_{n+1})$ the terms for a common companion $a$ are $(2/a)A_a L(A_{n-a},A_{n+1-a})$. There is also one successor-only companion of size $n+1-k$. Reflection counts an equal-size split with its original multiplicity. [Zuo's scaled moment formula](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/blob/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554/LongCycleBounds/BandMoments.lean) · [Original-row identity](TwoCycleRow.lean)

For $w=\cos\theta+ipS$ and $z=1/w$ there is an exact cancellation

$$
L(z^m,z^{m+1})
=z^{m+1}\bigl(\cos((n+1)\theta)+ip\sin((n+1)\theta)\bigr).
$$

At $p=1$, the real part is $\cos((n-m)\theta)$. At every other positive odd $p$ the magnitude is at most $p|z|^{m+1}$. Thus for $m=n-a$ the two factors in the common term approximate exactly the same cosine, $\cos(a\theta)$. [Pole projection](TwoCycleProjection.lean)

For $n\ge192$ and $n\le3m$, one has $m\ge64$. Bernoulli's inequality, applied with exponent $m/64$, gives

$$
|z|^m=(1+(p^2-1)S^2)^{-m/2}
\le \left(\frac{160}{159+p^2}\right)^{32}.
$$

Indeed $m S^2\ge2/5$. For $m=n$ the same reasoning with $m/192$ gives exponent 96. The base remains unchanged. Denote the right-hand kernels by $K_d(p)$ with $d=32,96$. For $p\ge13$,

$$
K_d(p)\le K_d(13)(13/p)^d.
$$

This follows from $(p-13)(13p-159)\ge0$. For $p=13+2i$ and $d\ge3$, the tail of $pK_d(p)$ is bounded by $13^3K_d(13)$ after summing $1/(i+1)-1/(i+2)$. The first five terms give the strict rational bounds $\sum_{p\ge3}K_{32}(p)<1/4$, $\sum_{p\ge3}pK_{32}(p)<7/10$ and $\sum_{p\ge3}pK_{96}(p)<1/25$, with all sums over positive odd $p$. [Kernel and exact rational checks](TwoCycleKernels.lean)

If $|x-c|\le1/4$ and $|y-c|\le7/10$ then

$$
2xy=\tfrac12\bigl((x+y)^2-(x-y)^2\bigr)\ge-\tfrac12(19/20)^2.
$$

Apply this to each common companion. Its nonnegative weight is $1/a$, and the weights sum to at most one since there are at most $k$ terms and $a\ge k$. The isolated old-cycle term is at least $24/25$. For $b=n+1-k$ we have $b\ge n/2$ and $nS\ge\sqrt{6n/5}>15$. The single new companion has absolute contribution at most $2(5/4)^2/(bS)\le5/12$. Consequently

$$
L(G_n,G_{n+1})\ge\frac{24}{25}-\tfrac12(19/20)^2-\frac5{12}
=\frac{221}{2400}>\frac1{12}.
$$

At the integer angular samples and at each intervening old zero this is the sign comparison required by the repository's middle-root argument. The positive normalizations $G_n,G_{n+1}$ can differ. The checked transfer now joins the exterior roots, the interior sign witnesses and the parity-dependent midpoint. [Square comparison](TwoCycleSquare.lean) · [Original pair projection](TwoCycleRowProjection.lean) · [Angular cell comparison](../angular-interlacing/DeterminantCellSigns.lean)

## Lean status

The normalized original row identity, signed pole projection, and square estimate have compiled on the research pin. Lean also checks the strict determinant margin $1/12$ for the normalized original permutation rows at every $n\ge192$ in the stated two-cycle range. The positive middle determinant and the actual exterior roots now give the complete root lists for the stated intermediate two-cycle range. [Original root-list theorem](TwoCycleOriginalInterlacing.lean) · [Pins, replays, and axiom audit](verification.md) [Original determinant](TwoCycleOriginalDeterminant.lean) · [Independent mathematical review](https://github.com/ProgramComputer/open-math-research/pull/407#pullrequestreview-6159023744)

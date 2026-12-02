# A direct projection through the first four-cycle transition

This proposed argument supplies the middle-root signs for consecutive strict-excedance polynomials $E_{n,k}$ when $n\ge251$ and $3k-1\le n<4k$. The successor at $n=4k-1$ contains a permutation type with four cycles. The written [three-cycle interlacing theorem](../three-cycle-complete.md) already treats this range by a derivative and a finite exterior calculation. The purpose of the direct comparison is to supply a shorter route to an end-to-end Lean proof of the all-cutoff theorem. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4) · [Two-cycle projection](https://github.com/ProgramComputer/open-math-research/pull/407)

**Formal verification**　🟨 Partial · Lean 4. The exact rational budgets below have been executed. Lean checks the projected identity for the two original permutation enumerators, including the first four-cycle successor. It also checks the radial estimates, the retained-square inequality, the weighted cosine sum and exact averaging on a subdivision of two integer grids. The combined sign estimate and its complete arithmetic certificate remain open. [Scalar lemmas](ThreeCycleCosineFloor.lean) · [Subdivision lemma](Subdivision.lean) · [Checks and pins](verification.md)

## The cycle products

Take $0<\theta\le\pi/2$ with $nS^2\ge6/5$, where $S=\sin\theta$. For $r=\pi/S$, $t=-\exp(-r\cos\theta)$, put

$$
G_m=\frac{r^m E_{m,k}(t)}{2(m-1)!(1-t)^m},\qquad
A_h=\mathrm{Re}\sum_{p=1,3,5,\ldots}(\cos\theta+ipS)^{-h}.
$$

Use $L(x,y)=(\sin((n+1)\theta)x-\sin(n\theta)y)/S$ and $D_h=L(A_h,A_{h+1})$. For up to three cycles the labeled cycle-set expansion gives

$$
G_m=A_m+\sum_{a=k}^{m-k}\frac{2}{a}A_a A_{m-a}
+\sum_{i,j\ge k,\ i+j\le m-k}\frac{2}{ij}A_i A_j A_{m-i-j}.
$$

For $h$ ordered cycle lengths summing to $m$, the initial coefficient in $G_m$ is $m2^{h-1}/(h!\prod a_i)$. Write $m=\sum a_i$ and use symmetry in the ordered lengths. This gives the displayed coefficients for $h=2,3$, also when some lengths coincide. At $m=4k$, the one additional term is $4A_k^4/(3k^3)$. [Original scaled cycle expansion in Lean](../lean/paired-profile/RepositoryScaledCycleProfile.lean)

In the adjacent-row comparison the common one- and two-companion terms become $2A_aD_{n-a}/a$ and $2A_iA_jD_{n-i-j}/(ij)$. The successor-only terms have $a=n+1-k$ or $i+j=n+1-k$. These carry the multiplier $-\sin(n\theta)/S$, also for the exceptional four-cycle term. The isolated term $D_n$ has principal value one.

## Keeping the principal square

For $d=\lfloor96m/n\rfloor$, put $K_d(p)=(160/(159+p^2))^d$. In this range all moments used have $m\ge k$ and $d\ge24$. Since $2d\le m$ and $mS^2\ge d/80$, Bernoulli's inequality gives $|\cos\theta+ipS|^{-m}\le K_d(p)$. For $p\ge13$, $(p-13)(13p-159)\ge0$ gives $K_d(p)\le(13/p)^d K_d(13)$. For $p=13+2j$, the resulting weighted summand is at most $13^3 K_d(13)/((j+1)(j+2))$. Summation telescopes. Let $T_m$ and $V_m$ be upper bounds for the unweighted and $p$-weighted odd sums starting at $3$, obtained by summing through $11$ and adding $13^3K_d(13)$. The code rounds each bound upward to a multiple of $10^{-7}$.

The signed projection at a single pole, as in the two-cycle proof, gives

$$
|A_m-\cos(m\theta)|\le T_m,\qquad |D_m-\cos((n-m)\theta)|\le V_m.
$$

If $|x-c|\le T$ and $|y-c|\le V$, completing a square gives

$$
2xy\ge \frac65c^2-\frac54(T^2+V^2+\tfrac25TV).
$$

Indeed, write $x=c+e$, $y=c+f$ and expand the square $(4c+5e+5f)^2$. For the one-companion term take $c=\cos(a\theta)$, $T=T_a$ and $V=V_{n-a}$. The positive squares have a uniform lower bound. Put $g_j=(1+\sin((2j-1)\theta))/(2S)$. Then $0\le g_j\le1/S$ and $2\cos^2(j\theta)-1=g_{j+1}-g_j$. For nonnegative decreasing weights $w_j$, each $w_j(g_{j+1}-g_j)$ is at least $w_{j+1}g_{j+1}-w_jg_j$. Summing with $w_a=1/a$ gives

$$
\sum_{a=k}^{n-k}\frac{2\cos^2(a\theta)}a
\ge H-\frac1{kS},\qquad H=\sum_{a=k}^{n-k}\frac1a.
$$

For a two-companion term put $s=i+j$, $c=\cos(s\theta)$, $a=T_i$, $b=T_j$, $v=V_{n-s}$ and $e=1/2+a+b+ab$. The product-to-sum identity gives $|A_i A_j-c/2|\le e$. The square comparison $2xy\ge-(T+V)^2/2$ for two quantities within $T,V$ of a common center therefore gives $A_i A_j D_{n-s}\ge-(2e+v)^2/8$. Alternatively, the product of the three principal cosines is $c(c+\cos((i-j)\theta))/2\ge-1/8$. Expansion of the three errors then gives a second bound. The cost per product is the smaller of

$$
(2e+v)^2/8,\qquad 1/8+(1+a)(1+b)(1+v)-1.
$$

For the single new companion $b=n+1-k$, the principal phases save a quarter in the upper cost. Set $u=k\theta$, $v=b\theta$ and $\alpha=n\theta$, so $u+v=\alpha+\theta$. Since $2\sin\alpha\cos(\alpha+\theta)=\sin(2\alpha+\theta)-\sin\theta\le1$, the product-to-sum formula gives $\sin\alpha\cos u\cos v\le3/4$. Thus $\sin\alpha\,A_kA_b\le(1+T_k)(1+T_b)-1/4$. For the remaining successor-only products use $|A_m|\le1+T_m$ and $1/S\le\sqrt{5n/6}$. The isolated term contributes at least $1-V_n$. Putting these bounds together gives the lower bound returned by [check.py](check.py).

## A finite rational check for all sizes

[boxes.py](boxes.py) uses height floors $N=251,300,400,500$, with the last range unbounded, and consecutive closed intervals $[K_0,K_1]$ of width $1/240$ for $k/n$. The indices 60 through 80 cover every ratio from $1/4$ through $(n+1)/(3n)$. When a box extends outside the required range the estimate covers the larger box.

Write $G=240$. Split each cell $[i/n,(i+1)/n)$ into $G$ equal pieces and distribute them across the $G$ bins of width $1/G$. Equivalently the integer piece $Gi+r$, with $0\le r<G$, has bin index $\lfloor(Gi+r)/n\rfloor$. Each bin contains exactly $n$ pieces before support restrictions. Dividing by $nG$ thus bounds a normalized sum by the corresponding sum of bin maxima with weight $1/G$. Apply this twice to double sums.

If the bin for $i$ has endpoints $u,U$, then $i/n\ge\max(K_0,u-1/N)$ and $i/n<U$. For the old one-companion cost, the residual ratio $(n-i)/n$ is at least $\max(K_0,1-U)$. For $i+j\le n-k$ with bins $[u,U)$ and $[v,V)$, we have $u+v<1-K_0+2/N$, and the residual ratio is at least $\max(K_0,1-U-V)$. On the successor boundary $i+j=n+1-k$ the single free index has $u<1-2K_0+2/N$ and $j/n\ge\max(K_0,1-K_1-U)$. These lower bounds control each inverse degree and radial kernel. The single successor boundary uses $(n+1-k)/n\ge1-K_1$. Reflection gives $H\ge 2(n-2k+1)/n\ge2(1-2K_1)$ since $1/a+1/(n-a)\ge4/n$. Finally $1/(nS)\le\sqrt{5/(6N)}$. The checker rounds each nonnegative cost upward and uses integer square roots for the upper square-root bounds.

Of the 84 boxes, 78 pass directly. The six remaining boxes have finite height and contain 615 admissible pairs. Direct rational evaluation passes all 615. The smallest lower bound among those pairs exceeds $12647/10^6$, at $(n,k)=(251,63)$, where the successor first permits four cycles. The smallest positive box bound exceeds $50861/10^6$. These are arithmetic margins for the proposed determinant argument. An independent agent reconstructed the cycle weights, square and telescoping inequalities, and ran a separate rational implementation of the earlier 120-exponent certificate on all 84 boxes and 615 individual pairs. A second independent agent checked the signed successor estimate for the current 96-exponent certificate and reproduced all 73 radial table entries for each weight, all 84 box bounds, and each of the 615 fallback margins. [Review of the current certificate](https://github.com/ProgramComputer/open-math-research/pull/410#pullrequestreview-6159339992) [Independent mathematical review](https://github.com/ProgramComputer/open-math-research/pull/410#pullrequestreview-6159115090)

The existing [middle-root transfer](../lean/angular-interlacing/IntermediateAngularMiddle.lean) and [exterior proofs](../small-row-windows/OriginalFiniteExterior.lean) supply the intended route to the original root lists. [Large intermediate exterior theorem](../lean/all-aspect-exterior/IntermediateOrderedExterior.lean)

Run the following from this folder with Python 3 and the standard library.

~~~sh
python3 -B check.py 251 63
python3 -B boxes.py
~~~

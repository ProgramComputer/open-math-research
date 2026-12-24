# No exact Hausdorff gauge for the class of planar Kakeya sets

## Statement

Let $\mathcal K$ consist of all compact subsets of the Euclidean plane containing a unit line segment in each direction. Let $h$ be a finite nondecreasing right-continuous function on $[0,\infty)$ with $h(0)=0$. Use countable covers by arbitrary sets of diameter below $\delta$, summing $h$ of their diameters. The supremum over $\delta\gt0$ of the infimum cover costs is $\mathcal H^h$.

For integers $j\ge0$ put

$$
D_j=3^j,\qquad I_j=[2^{-9D_j},2^{-3D_j}],\qquad
w_j=\sup_{d\in I_j}\frac{D_j d^2}{D_j d^2+h(d)}.
$$

**Theorem.** If $\sum_j w_j$ converges, every member of $\mathcal K$ has infinite $\mathcal H^h$ measure. If it diverges, some member of $\mathcal K$ has zero $\mathcal H^h$ measure.

Thus no single $h$ gives positive measure to every member and finite measure to any member. This answers the class question of Molter and Rela. The second case leaves open the measures of other members for the same gauge.

### The allocation principle

Think of band $j$ as paying for a fraction $p_j$ of the cover. The model cost is $p_j^2/w_j$ up to constants. For a finite collection of bands write $S=\sum_j w_j$. Cauchy–Schwarz gives

$$
1=\Bigl(\sum_j p_j\Bigr)^2\le S\sum_j\frac{p_j^2}{w_j}.
$$

Equality holds for $p_j=w_j/S$, so the minimum model cost is $1/S$. For example, two bands in a weight ratio of two to one should carry two thirds and one third of the load.

The model is a guide. The two directions use different fractions. In the lower bound, $p_j$ counts a fraction of sampled points, with multiplicity. Lemma 1 controls the loss from points sharing a pixel. Far out in a convergent series, the available weight is too small for a bounded budget. In the construction, $p_j$ is a fraction of horizontal length. Lemma 2 realizes the model upper bound on suitably chosen intervals. Divergence lets us take $S$ arbitrarily large while using fresh digits for each cover of the same set.

## Two estimates for the weights

Write $D=D_j$. Adjacent bands touch, and their union contains every sufficiently small positive diameter. We have $0\lt w_j\le1$. If $w_j\lt1/2$, clearing denominators gives, for every $d\in I_j$,

$$
D d^2\le 2w_j h(d).
$$

Conversely, for each $j$ choose $d\in I_j$ at which the ratio is greater than $w_j/2$. Then

$$
w_j h(d)\le 2D d^2.
$$

We will use this particular diameter to cover a whole portion of our example. No regularity relating $h(d)$ to $h(2d)$ is needed.

## A finite incidence bound

Fix $K\in\mathcal K$ and a positive integer $N$. For integers $0\le b\lt N$ take a unit segment of slope $b/N$. Its horizontal extent is at least $1/2$, so we can sample $N$ points on it with coordinates

$$
x_{bi}=a_b+i/(2N),\qquad y_{bi}=c_b+(b/N)x_{bi},\qquad 0\le i\lt N.
$$

Count with multiplicity. For a nonnegative integer $m$ with $T=2^m\le N$ use pixels indexed by $(\lfloor Tx\rfloor,\lfloor Ty\rfloor)$.

**Lemma 1 (Incidence bound).** If $n_Q$ is the number of samples in pixel $Q$, then

$$
\sum_Q n_Q^2\le 255 (m+1)N^4/T^2.
$$

**Proof.** The left side counts ordered pairs sharing a pixel. For fixed $b$, group the second direction $b'$ by the distance $\theta=|b-b'|/N$. Use $2^{-r-1}\le\theta\le2^{-r}$ for $0\le r\lt m$, and $\theta\le1/T$ for $r=m$. Overlaps only increase the bound. Each group contains at most $2N/2^r+1\le3N/2^r$ choices of $b'$ because $2^r\le N$.

For fixed $b,b',i$ there are at most $5N/T$ second indices by horizontal spacing. For any match, the two supporting lines evaluated at the **first** horizontal coordinate differ by at most $2/T$, since the coordinate discrepancies are at most $1/T$ and the slopes at most one. Subtract this relation for two matches with the same directions. Their first coordinates $x,x'$ satisfy $\theta |x-x'|\le4/T$. Thus for $r\lt m$ the first indices lie in an interval of length at most $16\cdot2^r N/T$ in index units. There are at most $17\cdot2^r N/T$ choices, also valid at $r=m$ by the trivial bound $N$. Within one group multiply the bounds on the number of second directions, first indices and second indices. The factors $2^r$ cancel. Summing over $N$ first directions and $m+1$ groups gives

$$
\sum_Q n_Q^2
\le N\cdot(m+1)\cdot(3\cdot17\cdot5)\frac{N^3}{T^2}
=255(m+1)\frac{N^4}{T^2}.
$$

## Convergence forces infinite measure

Suppose a member $K$ has finite measure. At arbitrarily small scales there are finite covers by coordinate squares with half-sides $d_i\gt0$ below the prescribed scale and $\sum_i h(d_i)\le C$ for one fixed $C\gt0$. Here the squares are auxiliary. To see this, start with a countable cover of cost at most $\mathcal H^h(K)+1$. Drop empty sets. Increase each diameter slightly within the scale, paying at most $2^{-i}$ extra by right continuity, including at zero. Open squares centered at one point of each set with the increased half-sides cover $K$. Take a finite subcover by compactness. This argument charges the increased diameters of the original sets and makes no estimate of the cost of the squares as Hausdorff covers.

Take the scale so small that all the half-sides can be assigned to bands $j\ge J$, where $w_j\lt1/2$. Use $N$ at least the largest $T_j=2^{9D_j}$ occurring in this finite cover. Assign each of the $N^2$ samples to one covering square. Let $p_j$ be the fraction assigned to band $j$ and $c_j$ its total cost. Then $\sum p_j=1$ and $\sum c_j\le C$.

At resolution $T=T_j$, square $i$ in band $j$ meets at most $(2Td_i+2)^2\le16T^2d_i^2$ pixels because $Td_i\ge1$. Apply Cauchy–Schwarz to the pixel counts on the union of these pixels, then Lemma 1 and the first weight inequality. Since $D=D_j\ge1$, we have $9D+1\le10D$. Thus

$$
p_j^2\le16\cdot255(9D+1)\sum_{i\text{ in band }j}d_i^2
\le 81600 w_j c_j.
$$

Summing the square roots and applying Cauchy–Schwarz again gives

$$
1\le81600 C\sum_{j\ge J}w_j.
$$

Convergence makes this impossible for sufficiently large $J$.

## Divergence supplies a single compact example

The construction uses a sign for each binary digit of the slope. Its contribution to the height is proportional to $x-t_i$, so changing that sign has little effect near $t_i$. We place these points in blocks to keep the tails of many graphs close to a common prefix. Each interval has $D$ cells but receives $2D$ points. The first $D$ are the left endpoints of the cells. The next $D$ continue the progression starting at the right endpoint of the last cell. Even in that cell, at least $D$ further digits are controlled before an unrelated block can affect the estimate.

Assume $\sum_j w_j=\infty$. At each stage $n\ge0$, choose a finite set $A_n$ of indices $j\ge\max(2,n)$ larger than all earlier choices, satisfying

$$
n+1\le S_n=\sum_{j\in A_n}w_j\le n+2,\qquad
w_j\ge (n+2)/D_j.
$$

For this stage the terms failing the last test have finite sum, bounded by a geometric series. Stop at the first crossing of $n+1$ using $w_j\le1$.

Partition $[0,1]$ at this stage into adjacent closed intervals with disjoint interiors, one per $j\in A_n$, of lengths $L=w_j/S_n\ge1/D_j$. For such an interval $[u,u+L]$, put $D=D_j$, $a=L/D$, and prescribe

$$
t_{D+i}=u+ia,\qquad 0\le i\lt2D.
$$

The index blocks $[D_j,3D_j)$ are disjoint across all stages. Set unused $t_i$ to zero. We have $|t_i|\le2$. Form the set $F$ of points

$$
\left(x,\sum_{i\ge0}\sigma_i 2^{-i-1}(x-t_i)\right),
\qquad 0\le x\le1,\qquad \sigma_i\in\lbrace-1,1\rbrace.
$$

The defining series converges uniformly on the compact product of the interval and the sign space. Its image together with the first coordinate is compact. For a desired slope $\lambda\in[-1,1]$, let $e_i$ be the digits after the binary point in an expansion of $(1+\lambda)/2$, using all ones for $1$. Taking $\sigma_i=2e_i-1$ gives slope $\lambda$. Each graph spans horizontal length one. Consequently $K=F\cup F^{\mathsf T}$, where the superscript swaps coordinates, is compact and contains a unit segment in every direction.

### Cost over one interval

Fix the interval for $j\in A_n$ and use the diameter $d\in I_j$ from the second weight inequality.

**Lemma 2 (Cost over one interval).** The part of $F$ above $[u,u+L]$ has a finite cover by sets of diameter at most $d$ and total $h$-cost at most $2\cdot10^6 L^2/w_j$.

**Proof.** Subdivide the interval into $D$ cells of length $a$. For cell $\ell$ numbered from zero, let $k=D+\ell$ and $\rho=a2^{-k}$. Its left endpoint is $t_k$. For $x$ in this cell, the distance $|x-t_{k+i}|$ is at most $(i+1)a$ while $k+i<3D$. Beyond that block the distance is at most $3$, and $i\ge D$ even for the last cell. Thus the absolute value of the tail starting at $k$ is at most

$$
2^{-k}\left(a\sum_{i\ge0}(i+1)2^{-i-1}
+3\sum_{i\ge D}2^{-i-1}\right)
=2^{-k}(2a+3\cdot2^{-D})\le5\rho.
$$

Here $2^{-D}\le D^{-2}\le a$ because $D\ge9$ and $L\ge1/D$. This is the purpose of the extra $D$ points. The uncontrolled part of the tail starts late enough to fit inside a constant multiple of $\rho$.

The first $k$ signs give at most $2^k$ affine functions of slope at most one in absolute value. Split the cell into $2^k$ subintervals of length $\rho$. Over each, the prefix varies by at most $\rho$. Including the tail gives vertical displacement at most $6\rho$. We use the looser square of half-side $33\rho$ centered at the prefix graph's left endpoint there. Also

$$
d\le2^{-3D}\le D^{-2}2^{-2D}\le\rho
$$

since $D\ge9$, $D^2\le2^D$ and $k\le2D$. Partition each side of a square into $\lceil264\rho/d\rceil$ equal pieces. The resulting small squares have Euclidean diameter at most $d$ and their number per original square is at most $(265\rho/d)^2$. The number of prefixes times the number of subintervals is at most $2^{2k}$. The resulting count per cell is bounded by

$$
2^{2k}(265\rho/d)^2=265^2(a/d)^2\le10^6(a/d)^2.
$$

The total cost for the $D$ cells is at most

$$
10^6\frac{L^2 h(d)}{D d^2}\le 2\cdot10^6\frac{L^2}{w_j}
=2\cdot10^6\frac{L}{S_n}.
$$

### Passing to the limit

Add the bounds from Lemma 2 over the intervals at stage $n$ and then include their reflected copies. The cost for the **same** set $K$ is at most $4\cdot10^6/(n+1)$, with diameters at most $2^{-3\cdot3^n}$. Both bounds tend to zero. This proves $\mathcal H^h(K)=0$ and completes the dichotomy.

## A consequence for countable covers

A smaller gauge can make every piece of finite measure null. We choose the decrease slowly enough that the series for the smaller gauge still converges.

**Corollary.** If $\sum_j w_j(h)$ converges, no $K\in\mathcal K$ has $\sigma$-finite $\mathcal H^h$ measure.

**Proof.** If $h(d)=0$ at some $d>0$, monotonicity makes $h$ zero throughout $[0,d]$. All sufficiently late bands would then have weight one. Thus $h(d)>0$ for every $d>0$.

Write $w_j=w_j(h)$, $r_j=\sum_{i\ge j}w_i$ and $\varepsilon_j=\min(1,\sqrt{r_j})$. The tails are positive and decrease to zero. The multipliers are positive, nonincreasing and tend to zero. The loss from dividing by them is summable, since

$$
\frac{w_j}{\varepsilon_j}\le w_j+\frac{w_j}{\sqrt{r_j}}
\le w_j+2(\sqrt{r_j}-\sqrt{r_{j+1}}).
$$

The second inequality follows by factoring $w_j=r_j-r_{j+1}$ as a difference of squares and using $\sqrt{r_{j+1}}\le\sqrt{r_j}$. The differences telescope.

Put $b_j=2^{-3D_j}$, so $I_j=[b_{j+1},b_j]$. Define $\varepsilon(0)=0$, set $\varepsilon(d)=\varepsilon_j$ on $[b_{j+1},b_j)$, and use $\varepsilon_0$ for $d\ge b_0=1/8$. This step function is nondecreasing and right-continuous, including at zero. At $b_j$ for $j>0$ its value is $\varepsilon_{j-1}\ge\varepsilon_j$. Consequently $k=h\varepsilon$ is an allowed gauge. For $d\in I_j$, set $A=D_j d^2$. Then

$$
A+k(d)\ge\varepsilon_j(A+h(d)),\qquad
w_j(k)\le w_j(h)/\varepsilon_j.
$$

The latter follows by dividing and taking suprema. The convergent case of the theorem gives $\mathcal H^k(K)=\infty$.

For any $E$ with finite $\mathcal H^h(E)$, fix $C>0$ above this measure. Given $\delta,\eta>0$, choose a finer scale at which $\varepsilon(d)\le\eta/C$ and use an $h$-cover of cost at most $C$. Its $k$-cost is at most $\eta$, including zero-diameter members. Hence $\mathcal H^k(E)=0$. If countably many such $E_n$ covered $K$, at any fixed scale their covers with budgets $\eta 2^{-n-1}$ for $n\ge0$ would cover $K$ at cost at most $\eta$. This contradicts infinite $k$-measure. No measurability of the pieces is needed.

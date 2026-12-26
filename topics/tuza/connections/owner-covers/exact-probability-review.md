# Independent review of the random construction

26 December 2026 UTC. Agent-assisted open review, independent of the construction. **Pass** for all five requirements of [Lemma 2](exact-support.md#3-specification-of-the-example). I checked the [probability argument](exact-probability.md) and its use of the [block costs](reservoir.md#2-size-choices-and-the-block-family). This review covers the existence lemma. It makes no priority claim and supplies no Lean or Rocq proof.

## Order of choices and simultaneous events

The scales are $a=sh^3$, $m=sh^2$, $q=sh^7$, $a\lambda=s^2h$ and $ka=s^3h^3$. For fixed large $C$ and $\epsilon=C^{-3}$, it suffices to choose the square $k=s^2$ so that

$$
\epsilon k\ge1,\qquad 2e^{-\epsilon^2 k/4}<\epsilon^4/2,\qquad
\epsilon^2 k/2880>2\log 2+1 .
$$

These choices precede the limit over powers of three $h$. The density $\delta=e^{-k}$ can be tiny. All estimates involving an inverse power of $\delta$ are used with $k$ fixed and errors vanishing as $h$ increases.

I checked (6) by centering each summand and using $\mathrm{Var}(Z)\le b\mathbb E Z$. The parameter $u/(2bM)$ keeps the exponential argument in $[-1,1]$. The conditional version follows by bounding each conditional second moment by $b^2$. In a permutation exposure a transposition replaces at most two pairs, even with one unmatched element. Thus the change in a count of pairs is at most two.

The binomial means in (7) grow at least linearly in $h$. Also $n^2(ek/r)^r\to0$ for $r=\lceil\log h\rceil$. The following table gives the exponential rates in the failure bounds, up to constant factors for fixed $C,s$. Each rate dominates the logarithm of the number of tests.

| Test | Rate | Logarithm of test count, at most |
| --- | --- | --- |
| Global link discrepancies | $q/\log^2 h$ | $(n+t)\log 2$ |
| Local link discrepancies, given $N_x$ of size at most $2a$ | $ta\lambda/\log^2 h$ | $\log t+(2a+t)\log 2$ |
| Fraction of bad pairs | $\epsilon^8 n/64$ | $t\log 2$ |
| Global matching counts and block costs | $q/\log^2 h$ | $n\log 2$ per family |
| Bad matching or blue block and auxiliary occurrences | $\epsilon^2 q$ | $t\log 2$ per family |

For (9) only $N_x$ is exposed before using independence of the other columns. For a fixed $Y$ of the prescribed size the mean common-neighbor count lies between $(1/2-\epsilon)k$ and $k$. Its lower tail uses $u=\epsilon k$. Exposing one row $M_v$ changes the fraction of bad pairs by at most $2/n$, giving the third rate. This argument precedes fixing the links.

For the degree and common-neighbor estimates of $D$, condition only on the tested one or two rows. The other rows stay independent. The estimate applies to **all** distinct vertex pairs, including nonedges of $D$. Their union of link neighborhoods has size $(2+o(1))m$. Since $m\lambda=k$ and $m\lambda^2=o(1)$, the avoidance probability tends uniformly to $\delta^2$. The degree estimate uses the same calculation with one row. In the squared discrepancy sum the three leading terms are $\delta^2 n|S|^2$ times $1,-2,1$. Diagonal errors cost $O(n^2)$ and the remaining errors are uniformly $o(n^3)$. This supplies the required cut estimate without a union bound over partitions.

## Matching and block estimates after fixing the links

The dummy element for odd sizes gives exactly the required law. For the global mean, replacing $s_y$ by $\lambda|S|$ in $s_y^2/(2a)$ costs a constant times the discrepancy in (8). For $S\subseteq N_x$ and $y\ne x$ both arguments are at most $2a\lambda$, so the Lipschitz factor is at most $2\lambda$. The aggregate error from (9) is $o(ka)$. The missing main term costs $O(a\lambda^2)$, the linear terms cost $O(m)$, and the actual matching at $x$ contributes at most $a\le\epsilon ka$.

In the sparse pairing lemma the expected number of unordered pairs of internal pairs is at most $\mu^2(b-1)/(2(b-3))\le 2\mu^2$. The upper coupling has success probability at most $(l-j-1)/(b-2l)$ at each live step. Extra independent uniforms after stopping preserve domination. Consequently the upper mean exceeds the true mean by at most $O(\lambda)\mu$ for each $y\ne x$. The lower mean loses at most $2\mu^2$. Since $\max\mu=O_s(h^{-1})$ and $\sum\mu=O(ka)$, both sums have error $o(ka)$. Couplings may be chosen separately for each test. Only independence across the different matchings within a test is needed.

For (10) the bound is at most $2(k+k^2)n^2\le4k^2n^2$. Cauchy–Schwarz now bounds expected bad matching occurrences by $4\epsilon^2 kn^2/a=4\epsilon^2 q$. This addresses the bias toward pairs with many common neighbors.

Each endpoint of an ordered red edge has mass $(1+o(1))/n$ pointwise. The two red edges intersect with probability $O(1/n)$ before conditioning. A specified blue cross edge therefore has ordered endpoint mass at most $(1+o(1))/n^2$ after conditioning. For an auxiliary edge use the bound $1/(n-4)$ for its outside vertex. Thus any bad family of at most $\epsilon^4n^2$ pairs has mass at most $(2+o(1))\epsilon^4$ for each of the twelve edges. Here and in Section 5 of the proof, $Y$ ranges over sets of size at least $(1/2-\epsilon)t$. The bound on the total expected count sums over all $P$ draws.

The additive error in (13) costs $O_s(P/n)=o(ka)$. The local matching and block tails have exponents at least $\epsilon^2ka/16$ and $\epsilon^2ka/2880$ respectively. Both beat $\log t+2a\log 2$ by the choice of $k$. The main terms add to the coefficient in (1), including a negligible rounding error. For the partition cost the ordered red pairs have asymptotically independent part indices uniformly over partitions. Writing $z=\rho_1\rho_2\le1/4$, the expected block cost is $4-4z-4z^2+o(1)\ge11/4-o(1)$. The eight auxiliary edges add at least $4-o(1)$ in expectation. Concentration uses independence across draws and allows dependence within each draw.

## Deletions and limits

Condition on the links alone when counting defects. Each group is internally simple. A matching cannot supply adjacent edges. For a two-edge path in a block group, condition on that group and bound the expected number of outside closing occurrences by $w$. With $w=O_s(h^{-3}\log h)$ the three expectations for repetitions, three-group triangles and two-group triangles are respectively

$$
O_s(h^4\log^2 h),\qquad O_s(h^6\log^3 h),\qquad O_s(h^4\log h).
$$

Their sum is $o(q/\sqrt h)$. Markov's inequality with threshold $q/\sqrt h$ permits intersection with every preceding event. Only the involved pairing triangles need removal from a matching. Deleting all participating block groups and the at most $t$ unmatched links costs $o(q)$ in total. No remaining triangle inside $V$ spans groups. Each surviving auxiliary vertex within its group has just the two prescribed neighbors there.

The local and partition estimates are for the full list, as needed before deletion. No preservation of those estimates on every surviving neighborhood is required. For each $C$ one can take $h$ large enough to bound the vanishing global errors by $q/C^2$ and local errors by $\epsilon ka$. This leaves absolute constants in the stated error terms.

## Supplementary check

With Python 3.13.5, the [supplied check](exact-check.py) reproduced the [log](exact-check.log) without differences.

~~~sh
python3 -B exact-check.py | diff -u exact-check.log -
~~~

I also checked 4,221 pairing distributions by exact integer recurrence, for every even $6\le b\le256$ and $0\le l\le\lfloor b/4\rfloor$. Let $F_{b,l}(z)$ count pairings by internal pairs. The partner of the first designated element gives

$$
F_{b,l}=(b-l)F_{b-2,l-1}+(l-1)z F_{b-2,l-2}.
$$

Use $F_{b,0}=(b-1)!!$ with $F_{0,0}=1$, omitting the zero term for $l=1$. After normalizing by the total count, the mean and lower indicator bound passed, as did every upper tail against the normalized coefficients of $\prod_{i=0}^{l-1}(b-2l-i+iz)$. The finite comparisons supplement the uniform coupling proof.

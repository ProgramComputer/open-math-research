# Independent mathematical review of the planar Kakeya gauge theorem

**Verdict.** Pass. I reconstructed both directions of `ExactGauge.classification` from the 20 Lean sources and found no mathematical gap. Together they prove `ExactGauge.resolution`, a negative answer to the exact Hausdorff dimension function question for the whole class of compact planar Kakeya sets. An individual member might still have positive finite measure for a particular gauge.

## Statement and covers

I checked [Molter and Rela, *Advances in Mathematics* 223 (2010), §1, pp. 673–674](https://doi.org/10.1016/j.aim.2009.08.019) against the [publisher’s text](https://www.sciencedirect.com/science/article/abs/pii/S0001870809002667) and [arXiv v2, p. 2](https://arxiv.org/pdf/0904.2710v2#page=2). Definition 1.1 allows nondecreasing, right-continuous gauges vanishing at zero. Doubling defines a separate subclass. [Rela, §2.2, p. 9](https://arxiv.org/pdf/1305.3752v1#page=9) repeats the two conditions, using continuous gauges in [§1.2, p. 4](https://arxiv.org/pdf/1305.3752v1#page=4). Lean covers both conventions. Negative arguments are irrelevant and nonnegativity follows by monotonicity.

`Kakeya` requires actual Euclidean unit segments in every direction. The product topology gives the usual compactness. In `CoverCost`, replacing diameter bounds by true diameters can only decrease cost. Conversely true diameters qualify, including zero. Nonnegative countable sums equal suprema of finite subsums. Thus `NullCost` says every scale has infimum zero. `FiniteCost` means precisely finite Hausdorff measure, since one may allow one unit above the supremum of the infima. The two conditions ruled out jointly are positivity for every member and finiteness for at least one.

## Reconstruction

Write $D=3^j$ and $w_j=\sup_{2^{-9D}\le d\le 2^{-3D}} Dd^2/(Dd^2+h(d))$. Adjacent bands meet. All weights lie in $(0,1]$ even if $h$ vanishes on an interval.

**Summable case.** Right continuity, including at zero, permits enlarging each diameter bound slightly below the cutoff with added cost at most $2^{-i}$ for distinct natural indices. Open squares of these radii admit a finite subcover. Choose $N$ after this step so $N\ge T=2^{9D}$ for every band used. Sample $N$ points at horizontal spacing $1/(2N)$ on each of $N$ segments of slopes $j'/N$.

At pixel width $1/T$, a slope shell of width $1/A$ has at most $3N/A$ partners per slope. For gaps at least $1/(2A)$, subtracting two collision residuals limits the active horizontal span to $8A/T$, hence at most $17NA/T$ first indices. The terminal shell $A=T$ handles the diagonal trivially. Each first point has at most $5N/T$ partners per other segment. Summing dyadic shells gives at most $255(9D+1)N^4/T^2$ ordered collisions, counting multiplicities.

A square of radius $d$ meets at most $16T^2d^2$ pixels. Assign each sample once. Cauchy–Schwarz and $Dd^2\le 2w_j h(d)$ for $w_j\lt 1/2$ bound the squared band mass fraction by $320000000w_j$ times band cost. A second Cauchy–Schwarz bound contradicts total mass one on a sufficiently small weight tail at uniformly bounded cost.

**Divergent case.** Discarding $w_j\lt (n+2)/3^j$ costs a summable amount for each fixed $n$. Disjoint finite packets far out can therefore have sums $S\in[n+1,n+2]$. Tile $[0,1]$ by lengths $L=w_j/S\ge1/D$. The disjoint digit blocks $[D,3D)$ encode all packets in one bounded focus sequence $t$. The graphs of $\sum_{i\ge0}\pm2^{-i-1}(x-t_i)$ form a compact set by uniform convergence. Binary expansions realize every slope in $[-1,1]$. Adding the coordinate swap supplies all unit directions.

In cell $\ell$ of width $a=L/D$, take $k=D+\ell$. Focus spacing $a$ bounds the next distances by $(i+1)a$ within the block. Beyond it $i\ge D$, so $3\le16a(3/2)^i$ since $a\ge D^{-2}$. The prefix error is at most $32r$ for $r=a2^{-k}$. The $2^k$ Lipschitz prefixes and $2^k$ horizontal subdivisions give $4^k$ squares of radius $33r$. Choose a band diameter with ratio above $w_j/2$. This needs no maximizer. Since $d\le 2^{-3D}\le r$, subdivision to radius $d/4$ costs at most $10^6 L^2 h(d)/(Dd^2)$ per window. These squares have Euclidean diameter below $d$. Using $w_jh(d)\le2Dd^2$, both copies together cost at most $4\cdot10^6/S$ with cutoff tending to zero. No comparison with $h(cd)$ is needed.

**Limits.** This was an independent agent-assisted source review. I did not run a Lean build, inspect the exported theorem, replay a kernel, or assess priority. The equivalence with the published infimum definition above is a mathematical reading of the formal cover predicates.

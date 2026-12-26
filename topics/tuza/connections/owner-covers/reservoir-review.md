# Review of the alternating block obstruction

26 December 2026 UTC. Independent agent-assisted open review by a reviewer who did not develop either construction. **Pass** for [the coloring obstruction](reservoir.md) and [the packing version](near-maximum.md). No Lean or Rocq checks.

## Scope

The correction $3p/2$ to $|B|$ in the bound on $2\tau$ is asymptotically sharp when each edge is in at most two contacts and $K$ consists of $p$ four-cliques. The [parity bound](parity.md#2-a-local-rank-test) gives this upper bound with no selected blocks. The [adaptive bound](adaptive.md) requires a triangle-free contact graph.

The constructed packing $Q$ is maximal because every triangle uses at least two of its edges. This also excludes private pages. The excess $2\tau-|B|-\alpha(K)$ is asymptotic to $p/2$ and the deficit $\nu-|Q|$ to $p/3$. In particular, relative error tending to zero in packing size cannot justify the proposed bound. The construction in this review leaves the maximum-packing question open and satisfies $\tau/\nu\to3/2$.

## Coloring and covering

1. The block costs are $2,3,4$ on six, eight and two cuts respectively. For biased independent bits the mean is minimized at equal probabilities. Sampling without replacement changes it by at most $12/n$. The stated exponential argument gives a lower-tail bound $\exp(-P/(16h^2))$ for one partition. The exponent dominates $n$. Expected counts of offending pairs and triples are $O(h^8)$ and $O(h^{12})$. Removing at most $h^{14}$ sets costs $o(P)$ uniformly. Linearity of the surviving family and the excluded triple force every triangle on $V$ into one block.
2. The retention rule excludes red edges and makes the retained blue edges a matching. A common lower-bound constant exists since $(1-1/d)^{48d}\to e^{-48}$. The good-array event fails with superpolynomially small probability. For arrays in that event each changed mark affects at most $r$ unchanged marked neighbors. The distance extension and clipping therefore give a bounded difference $2(1+r)$ and expectation error $o(1)$. Exposing independent marks **before** restricting to the good event gives the variance factor $1/d$. The tail exponents have orders $h^{12}/(\log h)^2$ and $h^{16}/(\log h)^2$, exceeding the logarithms of the respective test counts. The same good-array event serves every test, so its failure probability is charged only once.
3. The kept clique graph forces at most $2D_0$ missing cross edges. Each accounts for at most $2n/d^2$ opposite-side pairs of kept links. Splitting at $ct/(12d)$ gives the claimed bound on minority links. Before rounding down to the coefficients in (2), the lower bound retains $(3/4-O(h^{-3}))D_0+2R/3$, with error $o(P)$. Thus $R=O(P)$. The matching property prevents any link being charged twice in the forced block purchases. Dividing the counting error by $t/d^2=h^2$ leaves only $O(h^{29/2})$ omitted edges. The recursive packing of the clique loses $O(t)$ edges per depth.

## Realizing the support

The additional neighborhood bounds hold simultaneously by independent trials over $X$ and polynomially many binomial tails. For any fixed selection of contacts the matching property allows every remaining blue block edge to use two distinct free links. Random pairing at each vertex then incurs $O((n/d)^2)=O(h^{14})$ expected pair collisions. The outcome may depend on the selection. No union bound over selections is needed.

The residual clique graph loses at most $2n/d$ incident edges per vertex to pairings. Correcting parity costs at most three more per vertex, and removing a four- or five-cycle costs at most two. Even degrees and edge count divisible by three are exactly the divisibility conditions in [Barber, Kühn, Lo and Osthus, v3, Theorem 1.2, pp. 1–2](https://arxiv.org/pdf/1410.5750v3#page=2). Taking their $\varepsilon$ to be half the reciprocal of their fixed threshold parameter suffices.

The first packing covers every blue block edge. Deleting its uncovered blue edges preserves every contact. Each deletion lowers the cover number by at most one and destroys at most one triangle of the second packing. Counting its $p$ contacts recovers the lower bound on $3\nu$ within $o(p)$. No packing can consume more than $p$ red edges.

## Finite checks

With Python 3.10 or later and assertions enabled, the [supplied check](reservoir-check.py) reproduced the [log](reservoir-check.log) without differences.

~~~sh
python3 -B reservoir-check.py | diff -u reservoir-check.log -
~~~

An independent bit-mask enumeration reproduced all 729 families, 89,647 kept configurations and 160,572 maximum-degree partitions. The charging inequality also held across all 876,768 assignments including every tie choice. I checked all three red matchings for the block costs and the uniform pairing marginals for sizes two through nine. These checks supplement the asymptotic proofs.

## Update from the coordinator

A [subsequent construction](exact-support.md) addresses exact maximum size. See its [graph](exact-graph-review.md) and [probability](exact-probability-review.md) reviews.

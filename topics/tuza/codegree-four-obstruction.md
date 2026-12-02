# Why an arbitrary codegree-four pair need not reduce

**Exact computation; independent review pending.** This is a limitation of a proposed local approach, not a counterexample to Tuza's conjecture or to Kandasamy's selected-edge rules.

After the subcubic-link branch was removed, the next test was whether every edge of maximum triangle codegree four with two degree-eleven endpoints and non-WKE link components admits a reduction of its endpoint pair. The following example answers that proposed strengthening negatively.

Let $B=K_6$, with two marked vertices $u,v$. At each marked vertex glue a separate $K_{1,2,2,2}$, identifying the marked vertex with its singleton part. No other vertices or edges are identified or added. Call the resulting eighteen-vertex graph $H$.

Both marked vertices have degree $5+6=11$; all other vertices have degree five. Edges of $K_6$ and the six spokes in each added block have triangle codegree four; other edges have codegree three. Thus $H$ has maximum degree eleven and maximum triangle codegree four. Each marked vertex has link $K_5\sqcup K_{2,2,2}$, whose two components are non-WKE.

For a graph $B$ and marked set $U$, define the **reduction deficit** as the minimum of

$$
|X|-2|S|
$$

over all triangle packings $S$ and edge sets $X$ such that every triangle meeting $U$ meets $X$, and every packed edge outside $U$ belongs to $X$. A nonpositive value is exactly a reducibility certificate for $U$.

An exact optimization over all used-edge packing states and minimum transversals gives:

| Block and marked set | Packing edge states | Minimum deficit |
|---|---:|---:|
| $K_6$, two marked vertices | 256 | $-1$ |
| $K_{1,2,2,2}$, singleton part marked | 510 | $1$ |

See [reduction_search.py](code/reduction_search.py) and [certificates](results/codegree-four-blocks.json). The minimization includes triangles avoiding the marked set, rather than restricting the packing to triangles through its vertices.

**Why this is exhaustive.** Begin with the empty used-edge set. Repeatedly add every triangle disjoint from that set. The resulting state graph reaches the edge union of every triangle packing. Two packings with the same used edges have the same number of triangles and the same edges forced into $X$, so retaining one representative loses no objective values. For each state, include its forced edges, then recursively branch over the three edges of an uncovered marked triangle. Taking the smallest resulting cover gives the exact remaining cost. The finite minima therefore provide lower bounds as well as feasible examples. No floating-point optimization is used.

Every triangle in $H$ lies in one of its three edge-disjoint blocks. Any triangle packing and any cover decompose across those blocks. The outside-marked-set condition also decomposes. Thus the deficit for $U=\{u,v\}$ is additive:

$$
-1+1+1=1.
$$

The pair is not reducible in $H$.

This does **not** show that the degree-eleven case is inaccessible to local reductions. The example has adjacent degree-five vertices, so it fails known necessary conditions for a minimal counterexample, and it has other candidate edges and larger vertex sets. It shows why the next attempt must retain structural and edge-selection hypotheses rather than extending an arbitrary-pair lemma from the two endpoint links alone. Adding other edges can also create new packing choices; irreducibility of this pair must not be asserted for all ambient extensions.

**Review decision:** pursue selected-edge constraints or a larger marked set; do not extend a blind two-endpoint census on these hypotheses.

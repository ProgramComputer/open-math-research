# A limitation of two-endpoint spoke reductions

**Independently reviewed exact method obstruction. Formal verification is ⬜ None.** This does not resolve or refute Tuza's conjecture. No claim of novelty is made for the obstruction or its matching formulation.

There is an explicit 18-vertex graph $J$ with maximum degree eleven and maximum triangle codegree four, and adjacent marked vertices $u,v$, for which no local Puleo edge-reduction certificate can have its nonempty marked edge set contained in the edges incident to $u$ or $v$. This remains true with arbitrary local triangle packings, arbitrary local covers, and arbitrary subsets of the endpoint spokes.

Both endpoint links are copies of the same triangle-free eleven-vertex graph, rooted at its vertex 2. Its four root neighbors are independent. In fact, every codegree-four edge of $J$ has an independent common neighborhood, so choosing the densest maximum-codegree common neighborhood does not remove this pattern. The [exact checker](check.py) and [concrete graph and results](obstruction.json) identify all vertices and edges.

The graph itself has other edge reductions. For example, some non-spoke edges lie in a unique triangle. An ambient completion may add triangles on those edges. This result concerns the limits of a specified local certificate method; it does not establish that the neighborhood pattern occurs in a minimal counterexample.

## Why the finite check is exhaustive

Write $C$ for the four common vertices. The side graphs $D_u,D_v$ are disjoint copies of a triangle-free graph on ten vertices with sixteen edges; the two sides share only their common vertex labels in $C$. Every triangle of $J$ contains $u$ or $v$. The four triangles containing both are $uvc$, and each other triangle is an endpoint triangle on an edge of its side graph.

Consequently every triangle packing consists of one matching in each side graph and either no $uvc$ triangle or exactly one. If $uvc$ is packed, neither side matching may use $c$, since its endpoint spoke is already spent by the core triangle. The checker enumerates all 364 side matchings.

Let a certificate use a nonempty marked set $F$ contained in the endpoint spokes. Every packed side-link edge is outside $F$ and must belong to its selected cover $X$. Any additional selected side-link edge can be replaced, at no greater cost, by a spoke at its endpoint center: each such edge lies in only one local triangle. Thus it suffices to select the matching edges and arbitrary endpoint spokes. Write $Q$ for the selected spoke vertices on each side, and treat selection of the shared edge $uv$ separately.

The packing is nonempty. Otherwise its budget forces $X$ empty, although every allowed marked spoke lies in a triangle. Replacing $F$ by $E(S)\setminus X$ therefore gives a nonempty marked set and preserves all required conditions: a nonempty packing uses $3|S|$ distinct edges while $|X|\leq2|S|$.

For a side matching $M$, its unselected packed spokes correspond to $V(M)\setminus Q$. Every side edge incident with this set must belong to $M$ or meet $Q$. This is an exact condition: selecting $M$ and the spokes to $Q$ then covers every triangle using an unselected packed spoke. The checker tests it directly for each matching and all $2^{10}$ spoke masks. When $uvc$ is packed, it adds the side edges incident with the extra spent common vertex $c$ to the same coverage condition.

If no core triangle is packed and $uv$ is unselected, let $R$ be the common vertices whose spokes are spent but unselected, and let $B$ be the selected common-spoke vertices. The two sides must satisfy $R_u\subseteq B_v$ and $R_v\subseteq B_u$ to cover the relevant core triangles. The only active side states of zero cost, expressed as four-bit masks, are

```
(R,B) = (1,14), (3,12), (7,8), (9,6), (11,4), (13,2), (15,0).
```

Every $R$ includes bit zero and every $B$ excludes it, so no two zero states pair. The program includes all positive-cost and inactive states as well and computes the minimum combined defect exactly.

If $uvc$ is packed and $uv$ is unselected, every core triangle must meet the cover, so the selected common-spoke masks must have union $C$; the program permits overlap. If $uv$ is selected, it covers the core triangles at cost one. These alternatives exhaust all cases. In every case the minimum cover size minus twice the packing size is exactly one:

| Packed core triangle | Is $uv$ selected? | Minimum defect |
|---|---|---|
| None | Yes | 1 |
| None | No | 1 |
| One | Yes | 1 |
| One | No | 1 |

Since no defect is nonpositive, no certificate of the stated kind exists.

## Induced ambient completions

The same limitation holds for any ambient graph of maximum degree eleven in which this $J$ is induced. Both marked vertices already have degree eleven in $J$, so every triangle on their spokes remains wholly inside $J$. A packed triangle not wholly inside the induced graph uses no marked edge and has at most one edge in $J$. All three of its edges must therefore be selected. Remove that triangle from the packing and retain its possible single edge in $J$ in the cover, deleting the other selected edges. This removes at least two cover edges per removed triangle, preserves coverage of marked-spoke triangles and preserves the budget. Repeating gives the forbidden certificate wholly inside $J$.

This extension does not apply when unspecified edges between the two private sides are added: such edges can create new triangles using two existing side-link edges. They require a separate analysis.

## Reproduction and next question

From the repository root, using Python 3 and its standard library:

```sh
python3 topics/tuza/independent-common/check.py
python3 topics/tuza/independent-common/check.py --output /tmp/independent-common-obstruction.json
```

An independent agent-assisted review reconstructed the graph and optimized over all 245,064 nonempty triangle packings. The minimum deficit is one in each of the four cases. The review also checks the extension to induced ambient completions. [Review and reproduction](peer-review.md)

The [double-star link lemma](../double-star-link/README.md) supplies a stronger ambient compatibility test: in this pattern, three shared common vertices have degree-four anchors and independent contact triples in their links. Therefore the pattern cannot remain induced in an ambient graph satisfying the bounds and having no one-center edge reduction. A viable completion must add private-side cross edges. At the common vertices corresponding to labels 7 and 10, an edge is needed between the two copies of the private triple $\{3,4,5\}$; at common vertex 9, an edge is needed between the two copies of $\{0,1,3\}$. The same cross edge between the two copies of vertex 3 may satisfy both requirements.

The next unresolved question is whether these forced cross edges always provide a reduction. The old spoke-only obstruction does not include this additional information. In the shared twin-to-twin case the cross edge itself already has four exhibited common vertices, so its triangles are fully known under the global codegree bound and it becomes a possible additional marked edge.

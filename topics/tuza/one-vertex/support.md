# Extension to supports with odd cycles

This continues [Theorem 9 and Lemma 13](core.md). It uses the same minimality convention. We give a stronger test for the two indicated colors in a failure. This test permits odd cycles and unrestricted support order.

Use the matching criterion of [Lluís Eriksson, Theorem 1.1(ii), pp. 2–3](https://airr.science/papers/ARR-2026-0A6X7NTV5C944BBB/versions/v1/ARR-2026-0A6X7NTV5C944BBB-v1.pdf#page=3). A graph admits a **star reduction** if there are a nonempty matching $M$ and a vertex set $K$ of size at most $|M|$ meeting every edge outside $M$ with at least one endpoint in $V(M)$. The empty graph is excluded from the following test.

**Theorem 14.** Under the partition hypothesis of Theorem 9, assume that for all but at most three positive colors, every subgraph of their support having at least one edge admits a star reduction. Then $\tau(G)\le2\nu(G)$.

**Proof.** This hypothesis passes to subgraphs retaining the partition. Repeat the argument through Lemma 12 with this hypothesis in place of the support condition in Theorem 9. For each distinguished color $c$, consider the graph $H$ of Lemma 13. We show that $H$ admits no star reduction. Choose $M,K$ as in the criterion for a contradiction. The argument treats $K$ both inside and outside the matched vertices.

As before $c$ is inactive in $Q$. In $Q$ delete $M$ and all edges from $c$ to $V(M)\cup K$. Pack the triangles with center $c$ given by $M$. Pay the matching edges and the edges from $c$ to $K$. The criterion covers every affected triangle. This costs at most $2|M|$, so equality holds and the remainder $Q'$ is tight. As in Lemma 13, each nonisolated row still has at least two row neighbors. Every row originally seeing $c$ and having a row neighbor retains a nonempty bipartite graph at that row, since each remaining row neighbor originally offered at least two compatible colors and only $c$ could have been lost.

If $x\in K\setminus V(M)$, then $x$ has lost a color and no row neighbor. Its bipartite graph in $Q'$ has no matching saturating the row side, by the balance in Lemma 12. This is impossible by the deficient-row argument in Lemma 13. A two-row deletion gives a sensitive row-color edge with a surviving row neighbor.

Hence $K\subseteq V(M)$ and $|K|=|M|\ge1$. Choose $xy\in M$ with $x\in K$. The edge $xy$ is sensitive in $Q'$. Indeed, the triangle $cxy$ is covered by $cx$, while every other triangle through a deleted edge at $c$ is covered by the other payments or by $cx$. Restoring $xy$ thus has to raise the cover number by one. Row $x$ lost exactly one row neighbor and one color. The last two paragraphs of Lemma 13 now give the contradiction, whether or not its remaining bipartite graph has a perfect matching.

This proves that each of the four distinct colors from Lemma 10 has a subgraph of its support with edges and without a star reduction. $\square$

**Corollary 15.** The inequality holds if for all but at most three positive colors their support either is bipartite or has maximum degree at most two.

**Proof.** For a bipartite graph with edges, a maximum matching and a minimum vertex cover suffice. In a graph of maximum degree at most two, choose a component with edges. A path or even cycle is bipartite, so only the case of an odd cycle remains. For an odd cycle of length $2k+1$ take $k$ alternating edges as the matching. The remaining edges consist of a two-edge path and $k-1$ disjoint single edges. The middle of the path and one endpoint of each single edge suffice. This argument holds in every subgraph with edges. $\square$

The bound in the corollary concerns the number of row neighbors within a single support. Neither the row graph nor the graph on all vertices has bounded degree. For the full extension with one arbitrary additional vertex, it remains to handle supports containing subgraphs that survive the matching criterion.

# A test on unresolved demands

Reviewed partial theorem, 24 December 2026. Use the definitions and local packing lemma of [the forest proof](forest/forest.md). There is no formal verification.

Choose any maximum packing. Buy one minimum cover in each unit at the usual cost and buy every type 2 base. Consider all triangles that still have edges of **at least two** exceptional owners and remain uncovered. Call these the demands. Join each pair of owners in a demand to form a simple graph $J$. Mark a pair if both owners have type 2 and their demands using exactly those two owners include two disjoint cross edges in $R$.

**Theorem.** If every component of this graph has at most one cycle, then $\tau(G)\le 2\nu(G)$. In particular the result holds when the intersection graph of the exceptional owners is a pseudoforest, and always with at most three exceptional owners.

Indeed each marked pair must have paid bases opposite the shared vertex, or no disjoint pair of surviving cross edges is possible. In particular each marked pair here is marked in the sense of the [stronger matching lemma](marks.md). Every edge of $J$ is an edge of the intersection graph. The test permits arbitrarily many intersections where no demand remains.

## Assigning the payments

In each tree root arbitrarily and direct every edge toward the root. In each remaining component direct the unique cycle cyclically, and all other edges toward it. We will specify the sense of rotation on some triangles below. Each owner has at most one outgoing edge. Its job will be to pay for all demands with exactly the two owners of that edge, subject to the group rules below. The local packing lemma for type 3 uses only the tip description for one owner and cross edges in $R$. Its proof does not require the forest hypothesis.

The [matching lemma](marks.md) ensures that the marked edges form a matching even if several exceptional owners meet at one vertex. For a marked edge directed from $A$ to $B$ spend both owners' remaining payments on the two edges of $B$ through the shared vertex. Now $B$ has paid all three of its edges. This settles both outgoing jobs, even if the head of the edge leaving $B$ has its own obligations.

Each type 1 owner pays the two edges through the vertex shared with the owner it points to, or any two at a root. Each type 3 owner buys an opposite pair in its four-clique, using one of its own edges prescribed by the local lemma to meet all still-unpaid two-owner demands on its outgoing edge. With no such triangles take any opposite pair, subject to the choice below. These rules cover owners and pages.

At an unmatched type 2 owner, the remaining two-owner demands on its outgoing edge have cross edges with no two disjoint. This holds by definition if the other owner has type 2, by the local lemma for type 3, and since a type 1 owner already paid at least one edge at each of its vertices. If nonempty these edges have a common endpoint since the cross graph is bipartite. Buy the spoke at that endpoint, possibly on the other owner. With no such demands the payment is free. We can always count a payment twice if it is made twice.

## Demands using three owners

Such a triangle forces the unique cycle in its component. Each of the three owners has as its central edge the side of this triangle and has one private vertex relative to the three. The three pairwise intersections are the three distinct ends of the central edges. The six vertices are distinct by edge-disjointness. In particular there is just one such demand on these three owners.

A type 1 owner on this cycle already buys the central edge in either orientation. If a marked edge touches the cycle, its fully paid endpoint is on the cycle, since any attached edge points inward. This also covers the demand. In the remaining cases choose the orientation in advance as follows.

* With any type 2 owner on the cycle, its base cannot be central, or the demand would have been removed. It joins the private vertex to one end of the central edge. Direct the cycle so this owner points across that end. Spend its second payment on the central edge. This covers the three-owner demand and its entire outgoing job.
* If all three have type 3, on each of their pairs there is at most one two-owner demand. Indeed the local lemma on each side specifies a common endpoint there. If one pair has none, a tail on it can prescribe its central edge. If a two-owner demand uses a central edge, make that owner the tail on that pair and prescribe this edge. Otherwise each pair would require an unpaid cross edge of $R$ joining the two private vertices. The three cross edges would form an uncovered triangle of $R$, which is impossible.

All prescribed choices are local to the one cycle in each component. They respect the rules above. The total cost is at most twice the size of the packing.

The [independent review](cycle-review.md) gives examples separating these hypotheses. The criterion does not control a component with two independent cycles. It is a condition on an auxiliary graph, distinct from the [earlier sufficient condition on a triangle cover](../../../pseudoforest/README.md).

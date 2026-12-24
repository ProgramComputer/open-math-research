# Identical neighborhoods and different integral gaps

[Overview](README.md) · [Sources](sources.md) · Proposed proof, independent review pending

The [local marking obstruction](local.md) concerns the production of an actual cover by a rule. Here is a distinct obstruction for estimating even the **size** of an optimum from the distribution of incidence neighborhoods. It gives two graph-realizable incidence lifts of the same base, as opposed to comparing a graph with an abstract hypergraph.

For every $\epsilon>0$ there is a bound $D$ such that for every radius $r$ there are two finite simple graphs $A,B$ with the following properties.

* Their edge–triangle incidence graphs are connected, have maximum degree at most $D$, and have identical multisets of rooted balls of radius $r$. They are two-sheeted lifts of one common base incidence graph. The conclusion holds even with all nodes marked by their base projection and with a designated maximum packing marked on both graphs.
* They have the same number of graph vertices and edges, and $\nu(A)=\nu(B)=k$ for some $k>0$.
* Yet $\tau(B)=k$ and $\tau(A)>(2-\epsilon)k$.

This is a near-factor-two difference using actual instances. It rules out uniform additive estimation to error $o(k)$ in the incidence model. It does not contradict the possibility of a common valid upper bound $2k$, nor does it concern the full original-vertex metric where each example has a universal vertex.

## A bounded-degree graph with small independence ratio

Fix $\delta$ with $0<\delta<\min(1/4,\epsilon/4)$ and choose $g>2r+4$. There is a connected simple graph $J$ of girth at least $g$, with a perfect matching $M$, independence number below $\delta|V(J)|$, and maximum degree bounded solely in terms of $\delta$. We can require $|V(J)|>1/\delta$.

Here are details to avoid assuming a regular high-girth construction. On even $N$ take $d$ independent uniformly random perfect matchings with separate layer names. Let $s=\lceil\delta N/2\rceil$. In a given matching, the probability a fixed $s$-set is independent is at most

$$
\prod_{i=0}^{s-1}\left(1-\frac{s-i-1}{N-2i-1}\right)
\le \exp\left(-\frac{s(s-1)}{2N}\right).
$$

Expose the vertices of the set one at a time, conditional on all previous partners being outside. A union bound over at most $2^N$ choices and independence across layers give no such independent set with probability tending to one if $d\delta^2/8>\log 2$. The expected number of cycles of lengths $2,\ldots,g-1$ is bounded in terms of $d,g$. For length $a$ there are at most $N^a d^a$ ordered choices of vertices and layers. Each feasible choice has probability at most $(N-2a)^{-a}$ by successively exposing the required pairs within the separate matchings. Length two here counts repeated pairs in different layers.

Choose a realization with no independent $s$-set and fewer than $\sqrt N$ such short cycles. Delete the vertices of all these cycles and their partners in layer one. This deletes $O_g(\sqrt N)$ vertices. The induced remainder is simple, keeps a perfect matching and has independence ratio below $\delta$ for large $N$. At least one connected component has ratio below $\delta$ by additivity. It has order above $1/\delta$ and supplies $J,M$. In particular $J$ is nonbipartite.

## Two connected lifts and their cones

Write $n=|V(J)|$. Select an edge $e\notin M$ lying on a cycle. Such an edge exists because a cycle cannot consist entirely of matching edges. Make two two-sheet lifts $J_A,J_B$ of $J$. In $J_A$ switch sheets along just $e$ and in $J_B$ switch sheets along every edge. Both are connected. In the first case a cycle containing $e$ changes sheets, and in the second an odd cycle does so. Both inherit perfect matchings. The second is bipartite. The first satisfies

$$
\alpha(J_A)\le 2\alpha(J-e)\le 2\alpha(J)+2 <4\delta n
$$

by inspecting the two sheets separately and discarding one endpoint if necessary. The last inequality uses $n>1/\delta$.

Let $A,B$ be the cones over $J_A,J_B$ respectively, adding one universal vertex in each graph. Neither lift contains a triangle since a triangle would project to a closed nonbacktracking walk of length three in $J$. Every triangle in the cone therefore consists of two spokes and their base edge. Packing triangles is exactly matching in the underlying graph. Its covering problem is ordinary vertex cover there, since buying a base edge can be replaced by buying either endpoint spoke without increasing the cost. Hence $k=n$, $\tau(B)=n$ by the bipartition and perfect matching, and $\tau(A)=2n-\alpha(J_A)>(2-\epsilon)n$.

The incidence graph of a cone over a triangle-free graph is the subdivision of that graph once on every edge, with one extra leaf at every subdivision vertex. Thus both incidence graphs are connected two-sheet lifts of the incidence graph of the cone over $J$, including the projected copies of $M$ as marked blocks. Their maximum degree is at most $D=\max(3,d)$ and the base incidence girth is at least $2g$. Every projected ball of radius $r$ is a tree and is lifted identically twice, with the same labels. This proves the claims.

This uses the familiar cone obstruction for fractional covers, as in [Chapuy et al., example following Theorem 2.3, pp. 8–9](https://arxiv.org/pdf/1012.0372v2#page=8) and the [existing high-girth cover note](https://github.com/ProgramComputer/open-math-research/blob/07a420e0ff24daa595d212d923ed2fcd33f5d104/topics/tuza/connections/probability/extension.md). The extra point is to compare **connected lifts of the same base** at identical size, packing and full incidence data at radius $r$.

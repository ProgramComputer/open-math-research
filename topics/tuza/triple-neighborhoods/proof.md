# A triangle boundary inequality in common neighborhoods

Let $G$ be a finite simple graph with at most five triangles through any edge. For three distinct vertices $B$, let $H$ be the graph induced by their common neighbors. Write $F$ for any family of triangles in $H$ that does not contain all four faces of any tetrahedron. Let $v$ be the number of vertices used by $F$, let $e$ be its number of used edges, and let $b$ count the edges appearing in exactly one member of $F$.

**Theorem.** If $3b<2v$ or $11b<6|F|$, the ambient graph admits a packing–cover reduction. Consequently every edge-minimal counterexample to Tuza’s inequality of book number at most five satisfies

$$
3b\geq 2v,\qquad 11b\geq 6|F|
$$

for every such $B$ and $F$. Both assertions allow arbitrary maximum degree. The same conclusion holds when minimality is taken within any edge-deletion-closed subclass of graphs of book number at most five.

A reduction consists of a nonempty edge set $M$, an edge-disjoint triangle packing $P$ and a set $X$ of at most $2|P|$ edges, with every spent edge in $M\cup X$ and every triangle on a marked edge hit by $X$. In $G-(M\cup X)$ any packing extends by $P$ and any cover extends by $X$. Thus a reduction gives $\tau(G)-2\nu(G)\leq\tau(G-(M\cup X))-2\nu(G-(M\cup X))$. We use Puleo’s local reduction criterion. [Definition 4.2 and Lemma 4.3](https://arxiv.org/pdf/1308.2211v3#page=9)

## Local facts

The graph $H$ has maximum degree at most five. Indeed, for $x\in H$ and $z\in B$, every $H$-neighbor of $x$ gives a triangle on $xz$. Every $H$-edge belongs to at most two triangles of $H$ because it already has the three pages in $B$. In particular, every vertex link in $H$ has maximum degree at most two. Here a link is the graph on the neighbors of a vertex whose edges complete a triangle with that vertex.

Consider a cycle of length four in the link of a hub in $H$. Each rim edge belongs to its triangle through the hub. Suppose three rim edges also have a second $H$-triangle. After choosing the path of those three edges, the equality pattern of their second pages is $aaa$, $aab$, $aba$ or $abc$, up to reversal and renaming. Each second page is outside the rim because the cycle is chordless. The pattern $aba$ would put the hub, the two distinct page vertices and all three vertices of $B$ on the middle edge. The other three patterns have explicit reductions with packing and selection sizes $(8,16)$, $(7,14)$ and $(9,18)$. Each packed edge outside the selection already has five distinct hit triangles in the forced graph. Taking those edges as marks makes the witness valid in every completion. Thus a four-cycle has at least two singly covered rims whenever there is no reduction. [Certificates and graph reconstruction](three-rim-pages/README.md)

For a path on five vertices in a link, these are all five possible neighbors of the hub in $H$. Only the edge joining the path endpoints could be added within the link. The five vertices induce a triangle-free graph either way. A second page on a path edge therefore lies outside the path. Two neighboring rim edges with distinct second pages give reductions of sizes $(9,18)$ for an end pair and $(8,16)$ for the middle pair. Three consecutive rim edges with a common second page give a reduction of size $(7,14)$. The same five-page check applies to all marks. Three consecutive doubled rims either have a common page or contain consecutive distinct pages. This excludes four doubled rims on a five-cycle and gives at least two singly covered rims on that cycle. An entire five-vertex path has at least one singly covered rim. [Path certificates and reconstruction](five-vertex-path/README.md) · [Separate direct pentagon check](five-rim-pages/README.md)

## Counting boundary edges

Suppose none of the displayed configurations gives a reduction. Take $F$ nonempty. A used vertex is a boundary vertex when it meets a singly covered edge, and an interior vertex otherwise. Write $D,I$ for their respective counts. The link in $F$ at a used vertex is a simple graph without isolated vertices, with at most five vertices and maximum degree at most two. Its degree-one vertices correspond exactly to the singly covered edges of $F$ at the given vertex. Every boundary vertex therefore meets at least two such edges. Summing endpoint incidences gives $D\leq b$.

At an interior vertex the link is one cycle of length three, four or five. Multiple cycle components would need at least six vertices. In the length-three case the three neighbors span the opposite face of a tetrahedron, which $F$ omits by hypothesis. Each rim edge already has its only two possible $H$-pages in that tetrahedron, so all three rims are singly covered in $F$. For cycles of lengths four and five the wheel reductions give at least two singly covered opposite rims. The cycles remain chordless in the ambient link of $H$ because every link degree is at most two.

Write $p$ for the number of boundary vertices incident to four selected triangles. At every boundary vertex the link has at most four edges. To reach four it must have five vertices and exactly one path component, because a disjoint union of cycles and paths has as many edges as vertices minus its number of path components. The possibilities are a five-vertex path, or a triangle and a disjoint edge. In the path case at least one rim is singly covered by the path reduction. In the triangular case the omitted opposite tetrahedral face again makes its three rims singly covered. Each singly covered edge has a unique opposite vertex in its unique triangle. The charges to different opposite vertices are disjoint. We have therefore shown

$$
D\leq b,\qquad 2I+p\leq b,\qquad v=D+I.
$$

This proves $3b\geq2v+p$. Count vertex–triangle incidences. An interior vertex contributes at most five, an ordinary boundary vertex at most three and each of the $p$ exceptional boundary vertices four. Hence

$$
3|F|\leq 5I+3D+p\leq \tfrac{5}{2}(b-p)+3b+p\leq\tfrac{11}{2}b.
$$

The empty family satisfies both inequalities. This proves the theorem.

## Cycles, collapse and the remaining configurations

For chains over $\mathbb F_2$ use the number of simplices in the support as the norm. Toggle tetrahedral boundaries until a triangle chain $z$ is represented by one of minimum support modulo the image of the tetrahedron boundary map $\partial_3$. This minimum contains no full tetrahedral boundary. Every edge is on at most two $H$-triangles, so the support size of $\partial_2 z$ is precisely the number of singly covered edges. In any graph with no reduction of the kinds above,

$$
11\,|\partial_2 z|\ \geq\ 6\min_{w\in\mathrm{im}(\partial_3)}|z+w|.
$$

In particular every closed binary triangle chain is a sum of tetrahedral boundaries. Entire tetrahedral boundaries have zero boundary, which explains the exception in the original counting statement.

For every graph subgraph $J\subseteq H$, its clique complex collapses to a graph. Indeed $H$ has no five-clique, and each edge of a four-clique is in precisely its two faces from that four-clique. Each present three-simplex can be collapsed along one triangular face. The remaining triangle family contains no entire tetrahedral boundary: any four such faces from $J$ would have given a filled tetrahedron in its clique complex. Repeatedly delete a triangle together with a singly covered edge, which exists by the theorem. Each step is an elementary collapse. If $J$ initially has $v_J$ vertices, $e_J$ edges, $t_J$ triangles, $k_J$ four-cliques and $c_J$ components, the final graph retains $c_J$ components and $e_J-t_J+k_J$ edges. It follows that $t_J-k_J\leq e_J-v_J+c_J$.

In the [degree-eleven equality case](../high-codegree/missing-path/README.md), the three-vertex part $B$ of a common graph $K_{2,3}$ is unique. An edge of $H$ is in six ambient four-cliques precisely when it belongs to two $H$-triangles. For the forward direction the independent triple in the common graph is its unique part of size three. Conversely, the two $H$-pages and the three vertices of $B$ already give all six crossing pairs. There is no four-clique in $H$, since its opposite edge together with these six crossing pairs would violate the six-edge bound. In any component of edge-adjacent $H$-triangles one may therefore take all its faces as $F$. If $i$ edges are doubly covered, $3|F|=2i+b$ gives $4i\leq9b$. In the graph of face adjacencies, any nonempty induced subgraph has average degree at most $27/11$, using the same inequality for its selected faces.

The configuration of just two faces sharing an edge can still have a boundary. Its forced graph is the join of a diamond with an independent triple. Only the shared diamond edge has five forced pages. No reduction confined to this forced graph can use exclusively five-page marks. A packing of $s$ triangles would require at least $3s-1$ selections, so $s\leq1$. One packed triangle cannot hit the other pages with its two selected edges. A reduction must therefore use information beyond this single saturated edge, or a different argument. The factor-two conjecture at book five remains open.

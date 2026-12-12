# A one-center obstruction for two intersecting five-cliques

Two five-cliques meeting at a vertex do not force a reduction with packing confined to its closed neighborhood under the degree, book and reviewed clique-incidence bounds. In the graph below, for **every nonempty** such packing $P$, the fewest edges of the ambient graph meeting every triangle that shares an edge with $P$ is at least $2|P|+1$. The bound is attained. The ambient graph itself satisfies Tuza's inequality. The example isolates a limitation of the local method.

Write $r=9$. The complete link $L$ at $r$ has two disjoint four-cliques, on $0123$ and $4567$. Add the edge $26$ and one more vertex $8$ adjacent to $0,1,4,5$. There are no other link edges. To obtain the ambient graph, take the total graph of $L$ and add $r$ adjacent to the nine original vertices. Concretely, for each edge $e=uv$ of $L$ add a vertex $x_e$ adjacent to $u,v$. Join $x_e$ to $x_f$ whenever $e$ and $f$ share an endpoint. The triples $u,v,x_e$ are pairwise edge-disjoint triangles, one per rim.

## Exact local price

Every packing confined to the closed neighborhood of $r$ consists of the cones on a matching $M$ of $L$, together with a family $K$ of triangles in $L$ using disjoint edges outside $M$. Let $R$ be the set of all packed rim edges. For each $e\in R$ the exterior triangle on $e$ must be hit. At least $|R|$ separate purchases are necessary. In studying the other required triangles inside the closed star one may replace a purchase on an exterior edge of this triangle by $e$ itself. Such an exterior edge belongs to no triangle containing $r$.

The centered triangles that still require coverage correspond exactly to the edges of the graph $D$ on the nine link vertices whose edges are the rims outside $R$ incident to an endpoint of $M$. Each such triangle has one rim and two spokes. Purchasing an additional rim to hit it can always be replaced for this purpose by buying either of its spokes. Hence an ambient cover of the affected triangles has size at least $|R|+\tau_{\mathrm{v}}(D)$, where $\tau_{\mathrm{v}}$ denotes the vertex cover number. This size is attained by purchasing $R$ and the spokes at a minimum vertex cover of $D$. Every remaining unpaid packed edge is a root spoke, and all of its triangles are known. Thus the exact excess over $2|P|$ is

$$
|K|-|M|+\tau_{\mathrm{v}}(D).
$$

The checker enumerates all subsets of the 27 local triangles that are edge-disjoint. It evaluates vertex cover by branching on the endpoints of a remaining edge. Among 4,952 nonempty packings, the numbers attaining excesses $1,2,3,4,5$ respectively are $384,1849,2070,601,48$. This enumerates purchases anywhere in the completion through the exact formula, including purchases of edges outside the root neighborhood.

## Ambient checks

The graph has 27 vertices and 108 edges, degrees between 7 and 9, between two and five triangles on each edge, at most four four-cliques on an edge, and at most three common neighbors of a triangle. Its nine five-cliques pairwise meet in at most one vertex. In particular the two specified five-cliques meet at $r$. These counts can all be checked directly in the constructed graph.

For an explicit global packing, take the 17 exterior triangles and, for each original vertex, any three of its incident edge vertices as a triangle. This gives 26 edge-disjoint triangles, since different vertices' stars in the line graph have no common edge. Label the edge vertices $10,\ldots,26$ in lexicographic rim order. All 48 edges with endpoints of the same parity form a triangle transversal. Therefore $\tau\le48<52\le2\nu$ for this graph.

Run `python3 -B check.py` with ordinary Python 3. The checker starts from the displayed four-cliques and five additional edges. [Checker](check.py) · [Replay output](replay.txt)

# Six clique vertices with distinct exterior triangles

Let $K$ be a six-clique in a finite simple graph. Suppose every vertex of $K$ has degree at most eleven, and every edge $ij$ of $K$ lies in exactly one triangle $ijp_{ij}$ whose third vertex is outside $K$. Suppose all fifteen exterior vertices $p_{ij}$ are distinct. Then the six vertices admit a packing–transversal reduction for Tuza’s conjecture. Edges elsewhere in the ambient graph can belong to arbitrarily many triangles.

In particular, in an edge-minimal counterexample with maximum degree eleven and at most five triangles per edge, every six-clique either has a clique edge with no exterior triangle or has an exterior vertex adjacent to at least three clique vertices. The converse is not asserted.

## Proof

Partition $K$ into two triples. Pack all fifteen triangles $ijp_{ij}$, one per clique edge. They are edge-disjoint because the exterior vertices are distinct. Select the three edges within each triple, six edges in total. At each center $i$ also select the three spokes $ip_{ij}$ going to pages for which $j$ is in the opposite triple.

This covers all triangles with at least two centers. A triangle with three centers uses a within-triple edge. A triangle with two centers is one of the fifteen exterior triangles. If its centers are in opposite triples, both of its spokes are selected.

At a given center five neighbors are the other centers and five are its distinct pages. There is at most one further neighbor, private to this center. Otherwise another clique edge would acquire a second exterior triangle. Once the three cross-page spokes are selected, the remaining exterior neighbors are the two pages toward its own triple, together with this possible private vertex.

- With two remaining vertices, select one of their spokes.
- With three remaining vertices spanning a noncomplete graph, keep any two nonadjacent vertices and select the spoke to the third.
- With three remaining vertices spanning a triangle, add that exterior triangle to the packing and select its three edges.

In every case all triangles through this center and two exterior vertices meet a selected edge. Two centers have only one exterior neighbor in common, so extra packed exterior triangles from different centers share at most one vertex. Their edges are also disjoint from all fifteen original packed triangles.

If the last rule was used at $k$ centers, the packing has $15+k$ triangles and the selection has at most

$$
6+18+(6-k)+3k=30+2k
$$

edges. Mark every edge incident to $K$. All packed edges outside the marked edges belong to the selection. Every triangle touching a marked edge has a center and was checked above, including triangles containing vertices outside any prescribed small model. This is a reduction. Applying the standard smaller-graph packing and cover extension rules out this configuration in a minimal counterexample.

## Missing pages and lower-degree centers

More generally, allow some clique edges to have no exterior triangle. Every other clique edge has exactly one, and all its exterior vertices are distinct. Let $m$ be the number of missing pages, let $H$ be the graph of their clique edges, and let $h$ count clique vertices of degree at most ten. All clique vertices still have degree at most eleven. The following sufficient condition gives the same six-center reduction.

$$
2(m-\nu(H))\le h.
$$

In particular one page may be missing whenever at least two clique vertices have degree at most ten. These two vertices can be anywhere in the clique.

Pack the $15-m$ available page triangles and an edge-disjoint packing of $\nu(H)$ triangles in $H$. The internal packing uses only missing-page edges. Select the six within-triple clique edges. For each present crossing page, require just one of its two spokes to be selected. In the crossing $K_{3,3}$ assign a perfect matching to its left ends and the remaining six edges to their right ends. Keep these assignments for the present pages. Each center is now required to select at most two exterior spokes.

If a center has $d$ exterior neighbors and $r$ assigned spokes, select these and enough further spokes to have selected $\max(r,d-3)$ in all. There are at most three exterior neighbors left. With zero or one, their mutual edges need no cover. With two, select one spoke. With three, use the same independent-pair or exterior-triangle construction as above. The effective site cost, counting each extra packed triangle as two credits, is at most four when $d\le6$ and at most three when $d\le5$. As before, exterior neighborhoods of different centers have at most one common vertex. Thus all extra packings are disjoint.

The total effective cover cost is at most $6+4(6-h)+3h=30-h$, and the initial packing supplies $2(15-m+\nu(H))$ credits. The displayed hypothesis gives the required inequality.

One case with all six center degrees eleven has a separate repair. Suppose just the page on $uv$ is missing. At each of $u,v$, the four present pages leave two further exterior neighbors private to that center. Suppose these two private vertices are adjacent at both ends. Put $u,v$ in the same triple and select all three cross-page spokes at each center. At $u$ there is one same-triple page and the adjacent private pair. Pack the triangle on $u$ and that pair. Select the private edge and the spoke to the same-triple page. These two selected edges cost exactly the two credits of the extra triangle, and they cover all remaining triangles at $u$. Use the same construction at $v$. The other four centers each use the three-vertex rule at effective cost at most one. The total effective cost is $6+18+4=28$, supplied by the fourteen page triangles. The two extra triangles use private vertices on opposite sides and spend no page spoke. This repair was found during independent review.

The proof is a direct construction. **Formal verification is ⬜ None.** [Independent review](review/README.md) · [Puleo’s reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006) · [Kandasamy’s earlier endpoint reductions](https://arxiv.org/html/2610.15269v1#S4) · [Tuza’s original problem](https://doi.org/10.1007/BF01787705)

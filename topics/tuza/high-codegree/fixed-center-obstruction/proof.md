# Restricting a packing–cover reduction to an induced subgraph

In a finite simple graph a reduction consists of a nonempty set $M$ of marked edges, a set $X$ of selected edges and an edge-disjoint triangle packing $S$. Every triangle containing a mark must meet $X$, and every edge used by $S$ belongs to $M\cup X$. The budget is $|X|\le2|S|$. Removing $M\cup X$ permits any triangle cover in the remainder to extend by $X$ and any packing in the remainder to extend by $S$. This is the local reduction used in the book-five investigation. [Earlier reductions](../adaptive-four-cycle/README.md)

**Restriction lemma.** Let $H$ be an induced subgraph of $G$. A reduction in $G$ with all marks in $E(H)$ restricts to a reduction in $H$ with exactly those marks.

Keep the selected edges and packed triangles contained in $H$. A packed triangle outside $H$ has at least one outside vertex and hence at least two edges outside $H$. Both must be selected because every mark lies in $H$. Edge-disjointness makes these at least two separate charges for each discarded triangle. Removing the outside edges and triangles thus preserves the budget. An old triangle meeting a mark meets an old selected edge, and the retained packed triangles still use only marked or selected edges. The nonempty set of marks is unchanged.

## The 17-vertex graph

The [adjacency list](graph.py) specifies the graph $H$ on vertices $0,\ldots,16$. Its centers are $0,1$, and the common neighbors are $2,\ldots,6$. The only edges absent among these seven vertices are $(2,3),(2,4),(2,5),(5,6)$. A mark is eligible if incident to either center or contained in five known triangles. In $H$ there are 21 eligible edges, 56 edges in total, and 59 triangles. Every edge belongs to a triangle.

Here is the exact finite decision for $H$. For each nonempty packing $S$, every ineligible edge used by $S$ must be in $X$. Call this forced set $U$. Every triangle sharing an eligible edge with $S$ must also meet $X$, because that shared edge must be marked or selected. Conversely, any $X$ satisfying these conditions and the budget gives a reduction by marking precisely the used edges outside $X$. At least one is outside $X$ since $S$ uses $3|S|$ edges. A packing of size zero is impossible for a reduction in $H$ since every edge lies in a triangle.

The enumeration visits packings by increasing triangle index. After forcing $U$, it decides whether the remaining required triangles can all be met with at most $2|S|-|U|$ additional edges. It chooses one uncovered triangle and branches on its three edges. An edge covering only a subset of the triangles covered by a competing branch can be omitted. A set of edge-disjoint uncovered triangles gives a lower bound on the required budget. Failed budgets are reused only for exactly the same set of uncovered triangles and a smaller or equal budget. All 58,293,473 nonempty packings failed the decision. [Exact checker](check_packings.cpp) · [Counts by packing size](packing-counts.txt)

## A completion that defeats the marking rule

Extend $H$ by six disjoint pairs of adjacent new vertices. Join both vertices of each pair to every old vertex in its designated group. In order, the groups are

$$
(5,10,11),\quad (3,8),\quad (4,9),\quad (6,7),\quad (6,16),\quad (13,16).
$$

The pairs receive successive labels starting at $17,18$. These are all the added edges. The graph $G$ has 29 vertices, 88 edges and 86 triangles. Its edge counts by triangle multiplicity $2,3,4,5$ are respectively $41,26,7,14$. Its maximum degree is eleven. Each five-element common neighborhood of an edge spans at most six edges. No triangle has four common neighbors. These last two checks ensure consistency with the earlier local restrictions on a hypothetical minimal counterexample. [Graph reconstruction](graph.py) · [Six-edge bound](../three-missing/README.md) · [Four-common-neighbor bound](../adaptive-missing-paw/README.md)

The 21 eligible edges in $G$ are exactly the 21 eligible edges of $H$. By the restriction lemma, any valid reduction with these marks would give one in $H$, contradicting the exhaustive decision. This also excludes any certificate of the same kind obtained by revealing additional triangles in this completion. The two center neighborhoods are known in full at the start, and a revealed fifth triangle through an edge exhausts its book capacity. Hence a certificate obtained at any intermediate stage would still work in $G$.

To see the effect of changing the marks, take the four-clique on $3,8,19,20$. Mark its five edges other than $(3,8)$, select $(3,8)$ and $(19,20)$, and pack the triangle on $3,19,20$. Vertices $19$ and $20$ have no neighbors outside the clique, so every triangle on a mark is covered. The selection has size two and the packing has size one. Separately, a direct cover and packing in $G$ give $\tau(G)\le31\lt40\le2\nu(G)$. These witnesses are reconstructed by the verifier.

# The remaining common-neighbor graphs at codegree four

Fix a minimal counterexample within maximum degree at most eleven and maximum triangle codegree at most four. For an edge of codegree four write $H$ for the graph on its four common neighbors. The reviewed [four-cycle](four-cycle/README.md), [paw](paw/README.md), [diamond and clique](diamond-neighborhood.md) reductions imply $|E(H)|\le3$. The octahedral degree-six obstruction next to degree eleven also has a [reviewed reduction](octahedral-neighbor.md).

If $H$ has three edges, it is a path on four vertices, a three-leaf star, or a triangle and an isolated vertex. The star and triangle-plus-isolate have different attachment capacities: at a common vertex $c$ each endpoint's link has room for at most $3-d_H(c)$ additional private neighbors. A common vertex with two private contacts may participate in a triangle on those two private vertices. Such triangles must be accounted for when a side packing is allowed to use them.

For the star, the endpoints and the star center form a triangle completely joined to three independent leaves. Every edge of this central triangle has the other center and all three leaves as its four common neighbors. Consequently an outside vertex has at most one neighbor among the three centers. Each center–leaf edge has two common neighbors in the core and admits at most two outside common neighbors. In searching for a reducing pair, all three central edges can be considered. For each center the private graph outside the core is the same whichever other center is chosen as its partner.

The following explicit edge reduction handles a missing exterior contact. Label the centers $0,1,2$ and the leaves $3,4,5$. If spoke $03$ has no common neighbor outside these six vertices, take

$$
F=\{01,02,12,03\},\quad S=\{015,023,124\},\quad X=\{01,05,14,15,23,24\}.
$$

Every triangle on a central edge lies in the core by its codegree four. The only triangles on $03$ are $013$ and $023$. The displayed $X$ meets each triangle on $F$ and contains every spent edge outside $F$. The three packed triangles are edge-disjoint, and $|X|=6=2|S|$. By relabeling, all nine center–leaf spokes must therefore have an exterior common neighbor if no edge reduction exists. Each has one or two such neighbors. This preliminary deduction uses no maximum-degree bound and carries no priority claim.

For the triangle-plus-isolate, the two endpoints and the triangle form a $K_5$. In a reduction-free graph as above, an outside vertex has at most two neighbors in this clique. Otherwise an edge between two of its clique neighbors has all three other clique vertices and the outside vertex as common neighbors. Those four span at least four edges, contradicting the dense-neighborhood result. This reduces the next search to attachments indexed by vertices and pairs in a five-clique.

The main agent owns the three-leaf-star test. A separate proof attempt examines the triangle-plus-isolate shape. The immediate test is whether a packing and cover valid across both private sides still suffice after excluding a denser edge; a definite failure of a restricted template should be distinguished from failure of all edge reductions. Inspect the surviving structures and the edge-choice rule before increasing the finite domain. The unresolved path and the shapes with fewer edges remain in scope. [Kandasamy, §3.3](https://arxiv.org/html/2610.15269v1#S3.SS3)

The [subcubic census](subcubic-links.md) replicated Kandasamy's supplementary result and its investigation ended. The [complete-graph obstruction](complete-pair-obstruction.md) rules out uniform two-vertex reductions at higher codegrees.

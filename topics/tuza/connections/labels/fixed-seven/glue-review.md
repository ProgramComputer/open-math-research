# Review of the common-edge extension

**Verdict.** The extension works for every positive integer $t$. This is an agent-assisted review of the gluing argument, dated 24 December 2026. The reviewer developed the base construction. This review concerns the extension only.

Write $a$ for the tip of $018$. In each of $t$ copies identify the two endpoints of the attachment edge opposite the spoke $0a$, respecting their order. Make no further identifications. Call the resulting common edge $e$. It is unused in every displayed base packing. It is the opposite edge for a label that occurs just once in the base graph.

**Locality and optimality.** Vertices private to different copies are nonadjacent. Every clique of size at least three therefore belongs to exactly one copy, since only two vertices are shared. In particular each triangle packing partitions by copy, and in each copy its size is at most $28$. The union of the displayed packings attains $28t$, since none uses $e$. The packed edge status on each copy is unchanged, including on $e$. Thus each four- or five-clique has the same packed triangles and unused edges as before. There are exactly $21t$ units and $7t$ exceptional owners, all of type 3 with their original tips.

**Residual cost.** Every pair demand would lie within one copy, where none exists. The repeated prescription is valid. Its residual triangles in each copy are $013,024,156,257$. They avoid $e$ and have pairwise disjoint edges, also across copies. Hence $b=4t$. Repeating a prescription with no residual triangles instead gives $b=0$. For $t\ge2$, the displayed fixed cost exceeds $\lceil 7t/2\rceil$. The residual demands themselves do not link different copies. This example concerns connectivity of the ambient graph and of all its triangles under edge sharing.

**Connectivity.** In one copy, the demands $012,013,024,156$ respectively share edges with the following owner triples.

| Demand | Owners |
|---|---|
| $012$ | $018,029,125$ |
| $013$ | $018,034,136$ |
| $024$ | $029,034,247$ |
| $156$ | $125,136,567$ |

These four demands link all seven owners. The remaining demand $257$ shares an edge with $125$. Every page shares an edge with its owner. Each attachment has a face meeting a page on its spoke, and all faces of that attachment pairwise share edges. All triangles in one copy are therefore connected under edge sharing. Faces on $e$ link the copies. This proves the assertion for all triangles of the union.

Every vertex lies in a triangle. After any one vertex deletion, the surviving part of each triangle is connected and nonempty. Any two triangles previously sharing an edge still have at least one vertex in common. Their union over the connected triangle family therefore remains connected and spans every surviving vertex. This proves 2-vertex-connectivity.

**Check.** I ran `python3 -B glue.py` with assertions enabled. The script passed for one, two and three copies, including vertex deletion and triangle adjacency tests. The totals agree with $43t+2$ vertices, $139t+1$ edges and $117t$ triangles. The all-copy argument above uses the base packing bound. No Lean or Rocq coverage is claimed.

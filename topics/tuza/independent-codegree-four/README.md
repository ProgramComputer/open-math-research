# Tuza’s inequality when four-triangle edges have independent common neighbors

Let $G$ be a finite simple graph. Suppose every vertex has degree at most eleven and every edge belongs to at most four triangles. Suppose further that whenever an edge belongs to four triangles, its four common neighbors are pairwise nonadjacent. Then

$$
\tau(G)\le 2\nu(G).
$$

Here $\tau$ is the minimum number of edges hitting every triangle and $\nu$ is the maximum number of edge-disjoint triangles. In particular this covers $K_4$-free graphs of maximum degree eleven and book number at most four. The hypothesis concerns only the edges in four triangles, so it also permits some graphs containing $K_4$.

**Formal verification is ⬜ None.** The proof couples rooted neighborhood graphs around all three corners of a triangle. The component enumeration uses nauty. The remaining tests and the final packing and cover certificates use exact integer arithmetic. [Tuza’s primary statement](https://doi.org/10.1007/BF01787705) · [Puleo’s reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006) · [Kandasamy’s endpoint method](https://arxiv.org/html/2610.15269v1#S3.SS3)

## Reduction to local compatibility

The hypotheses are inherited by subgraphs. In particular, an edge still in four triangles after deletion has the same four common neighbors as before. Take a counterexample with as few edges as possible and discard isolated vertices. A reduction consists of nonempty marked edges $F$, a triangle packing $S$, and a set of selected edges $X$ meeting every triangle on $F$, with $E(S)\setminus F\subseteq X$ and $|X|\le2|S|$. Removing $F\cup X$ yields a smaller graph to whose packing one may add $S$ and to whose cover one may add $X$. Thus the counterexample admits no reduction. Every edge lies in at least two triangles, since an edge in no triangles can be deleted and an edge in a unique triangle can be marked with that triangle packed and its other two edges selected.

For a vertex $u$, consider any connected component $D$ of its link $G[N(u)]$. The neighbors of $v$ in this component are precisely the common neighbors of the spoke $uv$. Therefore $D$ has order between three and eleven and all its degrees are between two and four.

1. The four neighbors of a degree-four vertex in $D$ must be independent. A link edge cannot have three or more common neighbors *in the link*, since $u$ would join each of them in its ambient common-neighbor graph, or the ambient edge would be in five triangles.
2. Choose a packing $A$ of triangles inside $D$, a matching $M$ in $D-E(A)$, and a set $Q$ of vertices meeting the edges of $D-E(A)-M$. If $|A|+|Q|\le |M|$, mark the spokes from $u$ into $D$. Pack $A$ and all endpoint triangles on $M$. Select $E(A)$, the edges of $M$ and the spokes to $Q$. This covers the marked spokes at the required cost.

Enumerating all connected graphs of these orders and degrees, then applying these two necessary tests, leaves **88 component types**. Every one has at least nine vertices. Consequently a nonisolated vertex has just one link component, since two such components would exceed its degree bound. The [catalogue checker](../path-isolate/link-catalogue.cpp) verifies the matching test by forcing all residual edges outside $Q$ into $M$ and extending that matching on the unused vertices. It enumerates the edgeless packing as well as all edge-disjoint packings in $D$.

## Marking only spent endpoint spokes

Fix an edge $uv$ with $k$ common vertices $C$. An identification of the two endpoint links must pair the two copies of $C$ by an isomorphism of their induced common graphs. At interfaces with an edge inside $C$, the calculation keeps every such identification. For an independent $C$ it tests the following positive constructions. They suffice for the subsequent classification.

At the $u$ side let $D_u$ be the graph induced on its link after removing $v$. Define $D_v$ analogously. Their vertices overlap precisely in $C$, which is independent. Thus the edge sets of $D_u$ and $D_v$ are disjoint. Choose a matching $M$ in $D_u$ and a set $Q$ of its vertices. Pack the triangles obtained by joining $u$ to $M$. Select every matching edge and the spokes to $Q$. Require each edge of $D_u$ incident to $V(M)$ to lie in $M$ or meet $Q$. Every side triangle on a spent spoke is now covered. The cost of this extension is $|Q|-|M|$.

- With no packed $uvc$ triangle, the program may use a nonempty matching of cost zero on each side. Write $R=(V(M)\setminus Q)\cap C$ and $B=Q\cap C$. If $R_u\subseteq B_v$ and $R_v\subseteq B_u$, every core triangle on a spent unselected spoke is covered from the other side.
- To pack $uvc$, require both side matchings to avoid $c$. On each side additionally require all side edges incident to $c$ to meet $Q$. For each $c$ and each $B=Q\cap C$, compute the minimum side cost under these conditions. If $uv$ is selected, the sum of the two costs may be at most one. If $uv$ is unselected, require $B_u\cup B_v=C$, and the sum may be at most two. These are exactly the budgets obtained by adding the one packed triangle and the possible selected edge $uv$.

In either construction take $F=E(S)\setminus X$. This is nonempty since $S$ is nonempty and $|E(S)|=3|S|>|X|$. The preceding coverage checks address every triangle on these marked edges. Any additional edge between the private sides is invisible to the two endpoint links and creates no triangle on a marked spoke. The [compatibility checker](compatibility.cpp) enumerates the matchings and all spoke-cover subsets directly. It removes an identification only when a positive certificate works.

## Agreement at a third vertex

Call an identification a *map* between the two rooted links. Keep every map still possible after the pair tests. For any triangle $uvw$, a link type at $u$ specifies the ordered adjacent neighbors $(v,w)$. Denote this ordered pair, together with its link type, by $i$. Its reversal $\bar i$ describes $(w,v)$ in the same link.

A map across $uv$ relates $i$ to the ordered pair $j=(u,w)$ in the link at $v$. Let $O(i)$ be all such opposite pairs supplied by retained maps. At the third vertex $w$, the map across $uw$ supplies some pair $h=(u,v)$ in $O(\bar i)$. The map across $vw$ must supply its reversal $\bar h=(v,u)$ in $O(\bar j)$. Consequently a necessary condition is

$$
O(\bar i)\cap\{\bar z:z\in O(\bar j)\}\ne\varnothing.
$$

Delete a map if this fails for even one common vertex. Also delete an entire component type if even one of its roots has no opposite map. Both operations preserve every actual type and map in the hypothetical graph. Fix any isomorphism from each link to its catalogue representative. Its actual neighbors provide all root supports and every actual triangle provides the required third pair. This argument remains valid after each round. No converse realization assumption is used.

| Stage | Retained maps |
|---|---:|
| All rooted isomorphisms passing the edge tests | 151,308 |
| First compatibility round | 40,239 |
| Second | 9,250 |
| Third | 4,232 |
| Fourth and fixed point | 3,192 |

Only two types survive. Each is a triangle-free four-regular graph on eleven vertices, so every nonisolated vertex now has degree eleven, and every edge lies in four triangles. The graph6 encodings and the chosen angles are

| Link | Adjacent vertices chosen in the link |
|---|---|
| `J?B@xzoyEo?` | $0,5$ |
| <code>J?bFF&#96;wN?{?</code> | $0,4$ |

## One triangle of centers gives a reduction

Choose a vertex as center $0$, identify its link with its surviving type, and choose the two indicated adjacent neighbors as centers $1,2$ in that order. These three form a triangle. The graph is $K_4$-free because each vertex link is triangle-free. Each central edge has exactly three common neighbors apart from the other center. Its three tips are independent and have no neighbor among the centers other than that edge’s two endpoints. Tip groups for different central edges are disjoint. Each center has three remaining neighbors private to it. This describes 21 distinct vertices.

At each side of the central triangle, take every retained map matching the third center correctly. A model arises from maps on $01,02,12$ that agree on the identities of these centers. The resulting maps identify the three tips on each shared edge; all private labels can be chosen independently. This enumeration contains the model of any actual graph. The three link graphs determine every edge visible at a center. Other edges can be present between vertices that share no center.

The driver enumerates **85,248** labelled choices for the first type and **223,744** for the second. It fixes the order of the indicated neighbors. A three-tip group can be permuted simultaneously on its two incident sides, and the three private vertices can be relabelled separately on each side. Under these relabelings the choices use 12 and 344 representatives respectively. The [positive bundle](certificates/README.md) also checks 12 representatives for the reversed choice at the first type.

Each witness marks the 30 edges incident to at least one of the three centers. It supplies 12 to 16 edge-disjoint triangles and exactly twice as many selected edges. The checker verifies every triangle on the marked stars and every packed edge outside the stars. It repeats the check after adding all 54 unspecified noncenter edges at once. An exterior vertex cannot be adjacent to a center, whose eleven neighbors are present. Hence the same reduction works in the actual graph. This contradiction proves the claimed inequality by edge minimality.

## Reproduction and scope

From the repository root run

```sh
python3 topics/tuza/independent-codegree-four/verify.py --geng /absolute/path/to/geng
```

The [driver](verify.py) compiles both C++20 stages in a temporary directory, generates the connected simple graphs with `geng -cq -d2 -D4` at orders three through eleven, verifies model coverage and replays all positive certificates. The [computation record](results.json) records the domain and counts. The nauty version is pinned in the [topic verification record](../verification.json). There is no external optimization solver in this replay.

The degree-eleven subcase with at most three triangles per edge was already reported in Kandasamy’s supplement and strengthened by Tsujimura. The present proof addresses four-triangle edges with independent common neighbors, without restricting how many such edges can meet at a vertex. Tsujimura’s density theorem imposes a distinct restriction on their components. Munaro’s factor-$3/2$ theorem also requires each triangle to share at most two of its edges with other triangles. In the final hypothetical regular links here, all three edges of every triangle are shared. [Kandasamy’s pinned supplement](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Tsujimura, Theorem 1.1](https://arxiv.org/html/2611.11128v2#S1) · [Munaro, Theorem 3](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/186487135/manuscript.pdf)

## Independent review

A non-blind agent-assisted reviewer checked all single-center removals, reconstructed the endpoint maps and the two surviving link types, and regenerated the fixed-angle models using both orientations. This gave 617,984 compatible gluings and 36,364 distinct labelled graphs. The reviewer transported and checked a witness on every such graph, verified the 368 center-coloured classes, and checked the induction on edge count. Isolated vertices can be discarded throughout. [Independent review and reproduction](review/README.md)

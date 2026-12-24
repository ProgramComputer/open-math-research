# Trees and an ordering forced by the cover deficit

24 December 2026. [Agent-assisted review](units-review.md) passed. These are necessary conditions for a first failure of [Tuza’s inequality](https://doi.org/10.1007/BF01787705). The conjecture is open. No formal verification. No priority claim.

Suppose a simple finite graph $G$ violates the inequality but every proper edge subset satisfies it. Fix **any** maximum triangle packing $P$ of size $k$ and **any** minimum triangle edge cover $C$. Deleting one edge and paying for it gives $|C|=2k+1$. Write $A=E(P)$, and let $p(e)$ be the unique owner of each $e\in A$.

For every nonempty $S\subseteq A$, let $n(S)$ be the number of owners met by $S$. A cover of all triangles touching $S$ costs at least

$$
1+|S|-n(S).
$$

Indeed a cover costing $h$ would extend to $G$ by paying the $3n(S)-|S|$ remaining edges of the touched owners and then covering the graph with those owners deleted. The residual packs at most $k-n(S)$ triangles since the owners can be appended. Hence $2k+1\le h+3n(S)-|S|+2(k-n(S))$.

## Ordering with disjoint witnesses

Start with all packed triangles contained in $C$. Keep all edges of $C$ outside the packing available from the beginning. The remaining packed triangles can be added in an order with the following property. At each new owner $p$, for each edge $e\in p\setminus C$ there is a graph triangle through $e$ all of whose edges in $C$ were already available, either outside $A$ or on an earlier owner. For a fixed owner these witnessing triangles can be chosen pairwise edge-disjoint. No disjointness between different stages is asserted.

For a nonempty set $B$ of unfinished owners put $C_B=C\cap E(B)$. An unpaid edge of these owners is bad if every triangle through it hits $C_B$. Let $b$ count these edges. An owner has at most two unpaid edges. Suppose it has two, neither bad, yet cannot find disjoint witnesses avoiding $C_B$. Call this a collision, and let $h$ count the owners with collisions.

For such an owner $xyz$ and unpaid edges $xy,xz$, all witnesses are of the form $xyu,xzv$ with $u,v$ outside the owner, since $xyz$ itself is paid in $C_B$. Two such witnesses share an edge only if $u=v$. Thus every witness on either edge uses the same spoke $xu$ at one common apex $u$. We may pay $xu$ even when it is outside $C$.

Apply the bound above to $S$ consisting of $C_B$, all bad edges and both unpaid edges of each collision. Then $n(S)=|B|$, and $C_B$ together with one spoke per collision covers every triangle touching $S$. Consequently

$$
b+h\le |B|-1.
$$

Some owner has neither defect. Add it and repeat. In particular, when a newly added owner has two unpaid edges, at least one witness must touch a different packed owner. Otherwise the two witnesses could replace their owner and enlarge the packing.

## A spanning tree with all paid links fixed

For every $e\in A$ and every triangle $T$ containing $e$, choose a label $c(e,T)\in C\cap T$, independently, with the convention $c(e,T)=e$ whenever $e\in C$. Form the bipartite multigraph on $P\sqcup C$ with links $p(e)c(e,T)$ of color $e$.

For **every** such choice of labels the multigraph has a spanning tree using each color exactly once. In particular all paid packed edges are linked to their owners. The tree and the previous order need not be realized by the same witnesses.

To see this, take any nonempty set $S$ of colors and keep its links. Split its nonisolated components, writing $S_i$ for the color set of each one. A color is entirely in one component since its links share the same owner. In component $i$ there are $n(S_i)$ packing vertices. Its cover vertices hit all triangles touching $S_i$, by the label rule. Thus the component has at least $1+|S_i|$ vertices and graphic rank at least $|S_i|$. Summing gives the rank criterion for [Rado's independent transversal theorem](https://doi.org/10.1093/qmath/os-13.1.83). A forest representing every color has $3k$ links on $3k+1$ vertices, hence it is a tree.

One direct proof of the rank criterion uses the incidence vectors of links over the field with two elements. Their rank in each connected component is its order minus one by taking a spanning tree. For a family of color lists of vectors, suppose every union of lists has rank at least the number of lists used. Induct on the number of lists. A singleton list family has a nonzero choice. If a nonempty proper subfamily has equality, select independent representatives there first. Quotient by their span. The remaining lists satisfy the rank condition by adjoining the tight subfamily, so their representatives lift to an independent extension. If no proper nonempty subfamily has equality, select any nonzero first representative and quotient by it. Every remaining nonempty subfamily had one rank to spare and hence still satisfies the condition. This completes the induction.

As a consequence, fix the labels once and take the same tree for every $c_0\in C$. Rooting it at $c_0$ assigns each $c\ne c_0$ to the link toward its parent, hence to one packed edge of a triangle labelled $c$. Every packed triangle receives exactly two of these labels. The assignment keeps each common paid edge unless the corresponding link points from its owner toward a parent label. Compare [Magicalliuning, §1](https://gist.github.com/Magicalliuning/f1ba2afda72f22b8a3ea6f6648bc20a3/ea68f368452ea5a5afc3e50c7678ecfdee527e6a), which proves a related two-per-owner assignment by flow in a tight restriction. The present proof uses the extra unit of deficit in the full graph.

## The first joint failure

The [unit argument](units.md) provides at least two exceptional owners in every maximum packing of a first joint failure. Choose any one $p_0$. For nonempty $S$ not touching $p_0$ the same lower bound $1+|S|-n(S)$ holds. Indeed the graph obtained by deleting the owners of $S$ still has $p_0$ in the surviving maximum packing. It cannot be classified. In a classified residual the clique containing $p_0$ is a unit of the original packing, since no deleted edge is in this clique. Thus for nonempty $S$ avoiding $p_0$ the residual saves at least one cover edge relative to twice its packing number. This compensates for $\tau(G)=2k$. For arbitrary nonempty $S$ one always has the weaker lower bound $|S|-n(S)$.

In particular the order with disjoint witnesses applies upon taking $p_0$ fully paid initially. Such a minimum cover exists by the equality $\tau(G-E(p_0))=2k-3$ in the [joint argument](units.md). It gives the same conclusion for any minimum cover containing the three edges of $p_0$.

For the tree with an arbitrary minimum cover, add a dummy vertex joined to $p_0$ by links in all three colors of $p_0$. Every component in the rank argument avoiding $p_0$ has the original bound. A component containing $p_0$ gains the dummy vertex, which compensates for the weaker bound. Thus a tree with all $3k$ colors exists after adjoining the dummy. It uses exactly one of the three parallel dummy links, so deleting the dummy gives a spanning tree missing exactly one color of $p_0$. The missing color may depend on the labeling and the choice of tree.

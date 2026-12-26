# Exposed triangles inside tight restrictions

[Reviewed partial theorem](full-review.md), 26 December 2026 UTC. We use finite simple graphs. Rank is the largest number of edge-disjoint triangles. A graph is tight if its triangle edge cover number is twice its rank. After deleting edges we recompute the triangles and group them by chains of triangles sharing edges. The edges of each group form a positive label. Each remaining edge on no triangle is a separate label of rank zero.

Let $G$ violate Tuza with all proper edge restrictions satisfying it. Use [Liuning Peng's definitions, Lemmas 1 to 3 and proof of Theorem A](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4/25217da3392007fab75865282c41474797373ef6) for **the ambient graph**. An incidence $(R,e)$ of a triangle and its edge is missing if no maximum triangle packing of $G$ avoids $e$ and uses the two remaining edges of $R$. A triangle is fully exposed if none is missing. Exposures need not be simultaneous. Two consequences of Peng's lemmas will be used.

* If $(R,e)$ is missing and another triangle $P$ shares a different edge $f$ with $R$, then $(P,f)$ is exposed.
* For a given edge, the tips of triangles missing that edge are pairwise nonadjacent in $G$.

For any missing incidence, every maximum packing avoiding that edge uses exactly one of the other two edges. Using neither would permit appending the triangle.

**Theorem 1.** Let $H$ be a tight subgraph, meaning $\tau(H)=2\nu(H)$. Suppose one maximum packing of $G$ contains a maximum packing of $H$ and all its other triangles avoid $E(H)$. If $H$ has no triangle fully exposed in $G$, every triangle component in $H$ is a four-clique. Edges on no triangle do not matter.

Fix any maximum packing of $H$, size $h$. We may change it at will, keeping the exterior packing by hypothesis. Call its members owners. All unused edges, private pages and payments below are in $H$.

## 1. An indispensable edge at each owner

At each owner $R$ buy an edge $x_R$ with missing incidence. Among its private pages, meaning triangles other than $R$ meeting the packed edges only on one edge of $R$, consider those avoiding $x_R$. If they use one base, buy that base as well. If they use two, their tips must agree or two could be packed in place of the owner. Buy the common spoke as in Peng's payment rule. If there are none, buy nothing else.

These purchases cover $H$. Indeed a missed triangle $P$ would meet at least two owners. A missing incidence on $P$ would have to be on a used edge, because the packing extends to a maximum in $G$. Its owner has a different missing edge, which excludes that missing incidence by Peng's first lemma. This would make $P$ fully exposed.

Tightness forces exactly two purchases per owner, with no repetitions, and every payment is necessary. There are two possible kinds of owner.

* With private pages at multiple bases it lies in a four-clique formed by itself and a common tip with three unused spokes. All three private pages occur. The payments are $x_R$ and its opposite spoke.
* Otherwise there is just one base with private pages, namely $b_R$, different from $x_R$. The two purchases are $b_R,x_R$. Write $y_R$ for the third edge.

Call the second kind single-base. Since $x_R$ is necessary, some triangle $P_R$ is hit only by this purchase. It is neither the owner nor a private page. Any missing incidence of $P_R$ must be at $x_R$, by the same argument as for a missed triangle. It exists, so $(P_R,x_R)$ is missing.

Switch $R$ to any private page on $b_R$. The new packing avoids $x_R$. Thus $P_R$ originally met only one other owner $Q$, and its third edge $g_R$ is unused even after the switch. In fact the second owner does not change, and if the two other edges were packed together or separately there would be an exposure. They cannot both belong to one other owner since a triangle is determined by any two edges.

The target $Q$ is single-base. Otherwise write $Q=abc$ with unused spokes to $t$, and suppose $P_R$ uses $ab$ and $x_R=ad$. Then $P_R=abd$, with $d\ne t$ since $ad$ is packed. Neither $c$ nor $t$ belongs to $R$, since $ac$ belongs to $Q$ and $at$ is unused. Thus the private page on $b_R$ cannot use $ct$ since it has two vertices of $R$. Nor can it use both $at$ and $bt$, since then it would use $ab$. Consequently at least one of $act,bct$ remains private on $Q$ after the switch. But $P_R$ is now private on $ab$ with a different tip. This would augment.

It follows that each single-base owner points to another single-base owner by a triangle whose edges are

$$
P_R=\lbrace x_R,y_Q,g_R\rbrace.
$$

Indeed $y_Q$ is the only unbought position of $Q$.

## 2. Following a directed cycle

If any single-base owner occurs, take a directed cycle of distinct such owners $R_0,\ldots,R_{l-1}$, $l\ge2$. Use cyclic indices and abbreviate subscripts to indices.

Start at any $R_0$ and switch it to a private page on $b_0$. The edge $x_0$ is now free. As long as $i<l-1$ and $x_i$ is free, $y_{i+1}$ is packed by the as yet unchanged $R_{i+1}$. Since $(P_i,x_i)$ is missing, $g_i$ must be free. Replace $R_{i+1}$ by $P_i$, freeing $x_{i+1}$. Induction gives a maximum packing with $x_{l-1}$ free and $y_0$ also free.

For $l\ge3$ the connectors $g_i$ are pairwise distinct. Otherwise start at an index such that neither of two equal connectors is last. The process just described would use both. For $l=2$ the owners meet at just one vertex, and the two edges at that vertex in each are $x_i,y_i$. Each connector joins private vertices of the two owners and the pairs of private vertices are disjoint. Again the connectors differ.

Consequently $g_{l-1}$ must be in the starting private page on $b_0$. It has to be used by the missing incidence at $x_{l-1}$, was originally unused, and belongs to none of the inserted $P_i$.

Write $y_0=uw$ and $P_{l-1}=uwt$, with $g_{l-1}=ut$ and $x_{l-1}=wt$. We have $t\notin R_0$. The private page containing $ut$ has two vertices of $R_0$ and uses $b_0\ne uw$. Hence $b_0=uv$ for the last vertex $v$ of $R_0$, the private page is $uvt$ and $x_0=vw$.

Consider the triangle $vwt$. In the original packing $vw,wt$ are used and $vt$ is free, exposing the incidence at $vt$. Switching just $R_0$ to $uvt$ uses $vt,wt$ and frees $vw$, exposing that incidence too. Finally its incidence at $wt$ cannot be missing, since $uwt$ misses that edge and $uv$ exists. Thus $vwt$ is fully exposed, a contradiction.

## 3. Classification in the absence of a fully exposed triangle

Every owner therefore belongs to a four-clique with three unused spokes. Apply [the clique lemma](../packing-units/units.md) to $H$ with this packing. Every triangle is inside a four-clique unit. If two units share an edge, choosing minimum covers in both containing that edge gives a strict saving, contradicting tightness. Therefore each triangle component is a single four-clique. $\square$

**Corollary 2.** In a minimal strict failure $G$, delete any triangle $T$. Each positive label $H_i$ of [the component proof](components.md) contains a triangle fully exposed in $G$.

Indeed $H_i$ is tight, and any maximum packing there extends by taking $T$ and maximum packings in the remaining labels. If it has no fully exposed triangle then $H_i$ is one four-clique. It meets at most one vertex of $T$, since $G-E(T)$ has no edge between those vertices. Choose the face opposite the possible intersection. Each of its edges belongs only to triangles in the four-clique, since no such edge can be a spoke of a page at $T$. Delete the three edges of this face. A maximum packing in what remains can append the face, and a cover there need only add two opposite edges of the four-clique to cover $G$. This contradicts strict failure. $\square$

## 4. A fully exposed triangle with one positive residual component

**Theorem 3.** Some triangle $P$ is fully exposed in $G$ and all triangles of $G-E(P)$ are connected by edge-sharing chains. There may be edges on no remaining triangle.

First consider any triangle $T$ and any triangle $P$ inside one positive label $H_i$ after deleting $T$. The two triangles share at most one vertex. In $G-E(P)$ the whole triangle $T$ survives. Every other positive label $H_j$ after deleting $T$ survives as well. I claim each is connected to $T$ there.

Otherwise every page at $T$ using an edge of $H_j$ also uses an edge of $P$. Such a page has one spoke in $H_j$ and the other in $P$. The latter must join the unique shared vertex of $P,T$ to another vertex of $P$, giving at most two possibilities. For each such spoke at most one of these pages can occur. Indeed two different pages with that same spoke would give the third page at their common tip with both spokes in $H_j$. It would survive.

Thus at most two edges of $H_j$ lie on pages at $T$. These edges separate the remaining edges of $H_j$ from $T$ in the graph on the edges of $G$ with adjacency given by a common triangle. To see this, any triangle crossing out of $H_j$ must be a page at $T$, and every one of its edges in $H_j$ is among those removed. At least one edge of $H_j$ remains since the label is positive. This contradicts [Peng's connectivity theorem, Theorem 2](https://gist.github.com/Magicalliuning/d0b70fbe66e9acaa0ff98b17666ddc9a/50ac5b1145a3cb828a2760c1cee4d6232ad728d3). For clarity, any set of at most two edges can be avoided by a maximum packing in $G$. If its deletion from this adjacency graph disconnects it, the ranks of the remaining parts sum to $\nu(G)$. Restoring the deleted edges separately to each part cannot increase its rank. Every triangle lies in one restored part because it has at least one remaining edge and all remaining edges in that triangle are still adjacent. Covers of these proper restrictions give the contradiction.

Now minimize the number of edges in a positive label over all choices of $T$ and label $H_i$. Such labels exist, since rank zero or one cannot violate Tuza. In rank one all triangles pairwise meet. If they have no common edge, two triangles on the same edge together with one avoiding that edge force all triangles into a four-clique, covered by two opposite edges. In particular the packing number after removing any triangle of a minimal strict failure is positive.

By Corollary 2 we can choose $P$ fully exposed inside $H_i$. A positive component of $G-E(P)$ not connected to $T$ consists entirely of triangles of the old $H_i$. It cannot use any edge of $T$, and all other positive labels are connected to $T$ by the preceding paragraph. Such a component is strictly smaller than $H_i$ since it omits $P$. This contradicts minimality and proves the theorem. $\square$

## 5. How many isolated edges?

**Corollary 4.** One can choose $P$ in Theorem 3 so that at most one edge is left on no triangle. If one isolated edge remains, the four-clique formed by $P$ and its isolated spoke either has two opposite sealed edges or contains an edge of the minimizing triangle $T$. Here a sealed edge lies on no triangle outside the clique.

A surviving edge not on a triangle belongs to at least two triangles originally. Each must have used an edge of $P$. Thus this is an edge $ax$ from a vertex $a$ of $P$ to an outside vertex $x$ joining all three vertices of $P$. In the resulting four-clique the edge $ax$ is sealed. Conversely every such sealed edge becomes isolated. Two adjacent edges of a four-clique cannot both be sealed, by [the sealed-edge argument](../packing-units/units.md#checking-the-hypotheses-for-the-two-notions-of-first-failure).

Consider such a clique $D$ having just one sealed edge $e=ax$. At least one of the two faces containing $e$ is fully exposed. Indeed both faces have a singleton book on $e$. By [Peng's singleton book rule](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4/25217da3392007fab75865282c41474797373ef6), each incidence other than the one at $e$ is exposed. At most one face misses $e$ since the two tips are adjacent. Deleting the fully exposed face leaves no isolated edge. Any such edge would require a four-clique on that face, necessarily $D$ because $e$ is sealed. The incidence would require a second sealed edge there.

If $D$ has no edge of $T$, every face belongs to $H_i$. We may replace $P$ by this fully exposed face, since Section 4 gives connectivity of the positive part after deletion for every triangle in the minimal label. This proves the extra description.

Finally, two isolated edges must give different outside vertices $x,y$ since adjacent edges cannot both be sealed. The edge $xy$ cannot be present, or the sealed edge at $x$ would be in an exterior triangle with $y$. Both four-cliques have just one sealed edge since every edge of $P$ has the other vertex as an extra tip. At least one of these cliques has no edge in $T$, since otherwise $x,y$ would both belong to $T$. This gives a replacement as above. $\square$

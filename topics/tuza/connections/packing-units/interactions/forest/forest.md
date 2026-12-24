# A forest of exceptional triangles in one maximum packing

Reviewed partial theorem, 24 December 2026. This proof is conditional on the [unit lemma](../../units.md) and [tip lemma](../../path.md). See the [independent review](../forest-review-final.md). There is no formal verification. It extends the [two-owner argument](../../two.md). No priority claim.

## Statement

Let $P$ be a maximum packing of edge-disjoint triangles in a finite simple graph $G$. A unit is a four-clique with one member of $P$ and all three remaining edges unused by $P$, or a five-clique with two members of $P$ and all four remaining edges unused by $P$. An exceptional owner is a member of $P$ contained in no unit. Join two exceptional owners when they share a vertex of $G$.

**Theorem.** If this intersection graph is a forest, then $\tau(G)\le 2|P|$, where $\tau(G)$ is the minimum size of an edge set meeting every triangle of $G$. If there is at least one exceptional owner, the inequality is strict. In fact, under the forest hypothesis equality holds exactly when there are no exceptional owners and the units are pairwise edge-disjoint.

There is no restriction on the number of exceptional owners or on overlaps of units. In particular, a strict counterexample or an unclassified equality example must have a cycle of exceptional owners in **every** maximum packing. Here a graph is classified if each component of its triangles under edge-sharing adjacency has the edge support of a four-clique or a five-clique.

## Reducing to adjacent owners

Write $D$ for the union of the exceptional owners' edges and $R=G-D$. By the unit lemma, the units partition the other owners and every triangle of $R$ lies in a unit. A four-clique has a cover of two opposite edges, and a five-clique has a cover of four edges internal to the parts of a partition into three vertices and two vertices. Thus it suffices to cover all triangles meeting $D$ with at most two payments per exceptional owner on average.

A page of $X$ is a triangle on a base edge of $X$ and two edges of $R$ from the endpoints of that base to an exterior vertex called the tip. The tip lemma gives three possibilities for $X$.

1. There are no pages.
2. There are pages on just one base. This owner pays its base and can spend a second payment anywhere.
3. The pages use several bases. There is a unique common tip $t$. All three edges from $X$ to $t$ lie in $R$, and every base has one page. This owner can buy any prescribed edge of $X$ and its opposite in the four-clique $X\cup\lbrace t\rbrace$. The two payments meet $X$ and all its pages.

Call these types 1, 2 and 3 respectively. A triangle distinct from the owners cannot contain two edges of a single owner. If it meets three exceptional owners in edges, these owners are pairwise adjacent, which contradicts the forest hypothesis. Every remaining triangle that needs to be covered is therefore an owner, a page or a triangle $vxy$ for adjacent owners $X=vab$, $Y=vde$, where $x\in\lbrace a,b\rbrace$ and $y\in\lbrace d,e\rbrace$. The edge $xy$ belongs to $R$. Call it a cross edge for this pair.

## The local packing obstruction

**Lemma.** At a type 3 owner $X=vab$, all cross edges to $Y=vde$, if any, meet a single vertex of $\lbrace a,b\rbrace$.

The tip $t$ of $X$ is neither $d$ nor $e$, because $vt$ belongs to $R$. Neither $d$ nor $e$ can be adjacent in $R$ to both $a$ and $b$. Such a vertex would give a second tip on $ab$. Thus if the conclusion fails there are two disjoint cross edges, say $ad$ and $be$. We will replace $X,Y$ with

$$
vad,\qquad vbe,\qquad abt.
$$

These three triangles are edge-disjoint. The only edges of $R$ they use are $ad,at$ and $be,bt$. We free the first pair and the second pair independently.

Indeed, a unit containing $a$ and a unit containing $b$ cannot share an edge. Neither contains both $a,b$ since $ab\in D$. Each common vertex would be adjacent to $a,b$ in $R$, hence would have to be $t$. Thus the two units share at most one vertex.

For the pair $ad,at$, if any unit contains both edges, repack that unit avoiding them. Otherwise for each of the two packed edges, if present, use its unit. When two units are needed, they both contain $a$, so any shared edge is incident to $a$. They share at most one edge by the unit lemma. Have the first unit also avoid that shared edge. Each unit must now avoid at most two incident edges. This is possible with unchanged packing size. In a four-clique take the face opposite their common vertex. In a five-clique with forbidden edges $01,02$ take $034,123$. One forbidden edge can be supplemented by a second incident edge.

Use the same construction for $be,bt$. Repacked units on opposite sides are edge-disjoint, and the construction prevents conflicts on each side. Every edge of each chosen unit outside its original owners was unused, so no unchanged member of $P$ interferes. Adding the three displayed triangles in place of two owners now enlarges $P$, a contradiction.

## Buying the remaining edges

Root each tree arbitrarily. Each type 1 owner with a parent buys its two edges through the vertex it shares with its parent. A type 1 root buys any two of its edges. Each type 2 owner buys its active base. Leave the choices for type 3 owners open.

Ignore any savings in the unit covers at this stage. For each adjacent pair retain only the cross edges whose triangles these initial payments miss. Mark a pair if its retained cross edges contain two disjoint edges. Both endpoints must be of type 2. Type 1 has already paid at least one edge at each of its vertices, and the lemma excludes type 3. Further, each active base must be opposite the shared vertex $v$, since either paid edge through $v$ would preclude two disjoint retained cross edges. An owner has only one vertex opposite its base. At this vertex there is at most one other exceptional owner, since three owners there would form a cycle. Consequently the marked pairs are a matching.

For every marked pair, use both remaining type 2 payments to buy the two edges of the parent through $v$. This covers every cross triangle of the pair. The parent has now paid all three of its edges, so it also covers all its cross triangles toward its own parent. Its matched child needs no separate payment toward its parent.

Consider each unmarked pair from the perspective of its child.

* If the child has type 1, it already paid both edges through the shared vertex. A child in a marked pair must be the parent of that marked pair and has already paid all three edges.
* An unmatched type 2 child has one payment left. The retained cross edges form a bipartite graph on two vertices in each part with no pair of disjoint edges. If nonempty, they have a common endpoint. Pay the edge joining that endpoint to the shared vertex. This payment may be on the **parent**. It requires no change to the parent's own choices.
* A type 3 child can prescribe one of its own edges meeting every cross triangle toward the parent by the lemma. Pay that edge and its opposite. With no cross edges, or for a type 3 root, take any opposite pair as above.

Thus every cross triangle, every exceptional owner and every page is covered. Each marked pair used four payments together and every other owner at most two. Together with the unit covers this proves the theorem.

## Equality

Assume now that $\tau(G)=2|P|$. Units must be edge-disjoint. Otherwise we can save one payment by prescribing one shared edge to both unit covers. This is possible in either kind of unit by keeping the prescribed endpoints in the same part of the indicated partition, or using the matching containing the edge in a four-clique.

There can be no type 3 owner $X$. Root its tree at $X$. At least one edge from the tip to $X$ is packed, since otherwise $X$ would itself lie in a unit. That edge is in $R$, hence belongs to a unit. Prescribe it to the unit cover and use it for the root together with the opposite edge. This saves a payment.

The marked pairs depend only on the type 2 bases and their cross edges. Indeed only two type 2 owners can form a marked pair, and the initial payments on other owners cannot meet their cross triangles. Thus these pairs are independent of the roots. Every type 2 owner must belong to such a pair. Otherwise root its tree there and save the extra payment.

Nor can there be a type 1 owner. Choose it for a root. Each child has type 1 and pays both edges through the shared vertex, or has type 2 and is the parent of a marked pair, so pays all three edges. Thus the type 1 root itself needs just one edge, again a saving.

It remains to exclude a nonempty forest in which every owner is type 2 and the marked pairs form a perfect matching. Choose one marked pair $X=vab$, $Y=vde$ and root its tree at $X$. The other neighbors of $X$ or $Y$ are parents of their own marked pairs, so they already cover every cross triangle joining them to $X$ or $Y$. We are free to replace the four payments at $X,Y$.

Write $S=\lbrace v,a,b,d,e\rbrace$, with $ad,be$ disjoint cross edges. Neither owner has a page with tip outside $S$. Otherwise, say $abz$ is such a page. Pack $vad,vbe,abz$ as in the local lemma. The units meeting $ad,az$ are edge-disjoint from the units meeting $be,bz$, because no unit contains both $a,b$ and distinct units are now edge-disjoint. Thus the same repacking works and contradicts maximal cardinality.

Consequently every remaining triangle for the chosen pair is on $S$. If $S$ lacks an edge, take a partition into a triple containing both ends of the missing edge and a pair. The internal edges present give a cover of size at most three. If $S$ is complete, at least one cross edge is packed, since otherwise $X,Y$ form a five-clique unit. This cross edge belongs to $R$, so prescribe it to its unit cover and put its endpoints in the triple. Again at most three additional payments cover all triangles on $S$. Either case saves one payment and rules out equality.

Conversely, with no exceptional owners and no shared unit edges, the unit lemma gives a decomposition of all triangles among edge-disjoint units. The four-clique needs two edges since no edge meets every triangle. The five-clique needs four since a triangle-free graph on five vertices has at most six edges by Mantel's theorem. Thus equality holds, and every triangle component has the stated form.

# Every nonempty star deletion leaves slack at least two

26 December 2026. Assume the [joint assertion](sources.md) on all subgraphs. Among [exceptional graphs](exposure.md) take one, $W$, with the fewest edges. Thus $\tau(W)=2\nu(W)-1$, the total rank of any edge-disjoint family of four-cliques and five-cliques (ranks one and two) is at most $\nu(W)-2$, and its unique unclassified triangle component is not a five-wheel. Ignore isolated vertices. See also the [core comparison](core-comparison.md). Let $h=\nu(W)$. The slack of a graph $G$ is $2\nu(G)-\tau(G)$.

**Theorem 1.** If $D$ is any nonempty subset of the edges incident with a vertex $x$ of $W$, then

$$
\tau(W-D)\le 2\nu(W-D)-2.
$$

In particular $\nu(W-D)\ge h-\lfloor(|D|-1)/2\rfloor$. There is no restriction on the size of $D$ or on the link at $x$.

AI Math Experiments [Chapter 8, (Q2)](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/manuscript.md#L483-L500) treats one deleted edge and obtains additional conclusions in that case. Their [TUZA-29 induced-forest argument](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/graphforest/star.md) treats arbitrary nonempty stars under a different extremal hypothesis, comparing the triangle cover size with a maximum induced forest of triangles. The current proof concerns ordinary packings and the slack-one minimum.

The reason to use an entire star is that every lost triangle contains $x$. All other vertices and all edges away from $x$ therefore retain support. This lets us extend the packings in a putative smaller graph of slack zero or one with a matching in the link. A cover of the smaller graph makes the remaining link triangle-free, giving savings in the number of spokes needed to cover it.

## 1. A link estimate

Write $\mu$ and $\beta$ for maximum matching size and minimum vertex cover size in an ordinary graph.

**Lemma 2.** If $J$ is triangle-free and has at least one edge, then $\beta(J)\le2\mu(J)-1$. If it contains a four-cycle, $\beta(J)\le2\mu(J)-2$.

**Proof.** Take a maximum matching. On each matched edge choose an endpoint having no unmatched neighbor. Such an endpoint exists, since two distinct unmatched neighbors would permit augmentation and a common one would give a triangle. Omitting any one chosen vertex from the set of matched vertices still gives a cover. For at least three matched edges we may omit two, as some two chosen vertices are nonadjacent.

Suppose the matching number is two and there is a four-cycle. All other vertices form an independent set. The neighbors of each of these on the cycle lie on just one side of its bipartition. Two such vertices seeing opposite sides, one each, would permit a matching of size three using the remaining cycle edge. Thus one side covers all edges. $\square$

Put $B=W-D$. For any edge set $C$ covering every triangle of $W-x$, let $J(C)$ be the link of $x$ in $W$ after deleting edges in $C$ and vertices $u$ with $xu\in C$. This graph is triangle-free. A vertex cover of it pays for all remaining triangles by taking the corresponding spokes at $x$.

Suppose we have a cost $|C|=2b-1$ and can append any matching in $J(C)$ through $x$ to $b$ triangles avoiding them in $B$. If $J(C)$ is nonempty in edges, this contradicts $\tau(W)=2h-1$, since

$$
\tau(W)\le |C|+\beta(J(C))\le2b+2\mu(J(C))-2\le 2h-2.
$$

It also suffices to pay **one extra spoke** and use the graph obtained from $J(C)$ by removing that vertex, provided the graph still contains a four-cycle. Likewise, when $|C|=2b$ the same contradiction holds without that extra spoke if $J(C)$ contains a four-cycle. In all applications with $C$ minimum in $B$, the graph $J(C)$ has an edge. Indeed $\tau(B)<\tau(W)$ since each edge of $D$ belongs to some minimum cover of $W$ by the [triangle deficit theorem](triangle-deficit.md).

## 2. The units that can remain

Suppose the theorem fails. The hereditary assumption implies that $B$ is classified (equality, with every triangle component a four-clique or five-clique) or near-tight (slack one). Every edge of $W$ off $x$ belongs to a triangle of $W-x$, since at most one of its at least two triangles uses $x$. Every vertex other than $x$ therefore remains on the triangle support.

Call an edge of a clique exposed if a triangle outside the clique uses it. Use the [four-clique](triangle-deficit.md) and [five-clique](five-exposure.md) restrictions, which say the unexposed edges in $W$ form a matching.

**Lemma 3.** Every four-clique or five-clique $U$ with at most one exposed edge in $B$ is a five-clique missing $x$ and contained in $N_W(x)$.

**Proof.** If $x$ belongs to $U$, no edge of $U-x$ gains an exposure on restoring $D$. This leaves at least two incident unexposed edges in $U-x$. Otherwise every vertex of $U$ must see $x$ in $W$, since at a nonneighbor at most one incident edge would be exposed. If $U$ has order four, then $U$ with $x$ is a five-clique and at most one edge of $U$ is exposed outside this five-clique. Again this is impossible. $\square$

In particular all isolated units of $B$ are five-cliques in the link. In each such unit we may choose a minimum cover by partitioning it into a triple and a pair and taking all within-part edges. The uncovered graph is $K_{2,3}$. Any matching in the unit can be avoided in a packing of two triangles, since the matching extends to a four-cycle whose complement in the clique consists of two triangles. Both properties also apply to an attached five-clique so long as any shared edge used by the rest of the packing is avoided there.

If $B$ is classified, take $b=\nu(B)$ and a minimum cover $C$ made of unit covers. There is a unit since $W-x$ has triangles by the first paragraph of this section and minimum degree at least five. The graph $J(C)$ contains a four-cycle and every matching can be appended to optimum unit packings. Lemma 2 now gives the contradiction for $|C|=2b$.

Thus $B$ is near-tight. Write $P$ for its unclassified triangle component. Unless otherwise stated we take $b=\nu(B)$, include minimum covers and optimum packings of the isolated units with those of $P$, and use $|C|=2b-1$. Isolated units can always accommodate a matching. We need only handle $P$.

## 3. An unavoidable edge

Suppose $g=ad$ is unavoidable in $B$. Then $F=B-g$ is classified with $\nu(F)=b-1$ by [Shi’s one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). The triangles on $g$ are its pages. Each unit meets at most one page in an edge, since an endpoint of $g$ outside the unit sees at most one vertex of that unit in $F$. Otherwise a triangle would extend its triangle component. Consequently every unit of $F$ satisfies Lemma 3. At least one page is free, meaning its other two sides lie in no unit of $F$. Indeed, if each page met a unit in an edge, choose a minimum cover of each unit containing its contact edge if present. These covers together meet every triangle of $B$ for $2\nu(F)=2b-2$ edges, a contradiction.

There must be a unit. Otherwise, away from $x$, all vertices are endpoints or tips of pages. Each tip different from $x$ has degree at most three in $W$, counting $a,d$ and possibly $x$. In their absence there are too few vertices. Also $x$ is not an endpoint of $g$, since the side opposite $x$ on a free page would have no triangle avoiding $x$.

If there is a free tip $q\ne x$, pack its page and use a cover $C$ paying $g$ and minimum covers of the units in $F$. Pay also the spoke to $q$ if present. Every matching remaining in $J(C)-q$ avoids the chosen page, since $g$ is paid and $q$ removed. Pack all units avoiding the matching. We may ensure $J(C)-q$ contains a four-cycle. Take a unit of $F$ and, if it contains $q$, put $q$ in its triple. The residual bipartite graph inside that unit still contains $K_{2,2}$ after omitting $q$. This is the extra-spoke case of Section 1.

Otherwise the only free tip is $x$. Now take $b'=\nu(F)$. Cover the units of $F$ at cost $2b'$, including in each cover its side on a page if there is one. This covers all triangles off $x$, since every other page touches a unit. The graph $J(C)$ contains a four-cycle and a matching there can be appended to $b'$ triangles in the units. This gives the contradiction for $|C|=2b'$.

## 4. A wheel or a missing edge

The remaining possibilities for $P$ are the five-wheel, the five-clique missing an edge and the attached shapes in [Lemma 5 of the core reduction](bipartite-core.md), by minimality. In each case $P$ has diameter two, so an isolated unit can meet $P$ in at most one vertex.

Suppose first that $P$ is a five-wheel. The vertex $x$ cannot be its center, since a rim edge would lie on no triangle off $x$. If $x$ lies on the rim, let $a$ be its next rim vertex, $c$ the next after $a$, and $y$ the center. The edge $ac$ needs a second triangle in $W$, which must come via $x$. But in the resulting four-clique $xacy$ both $ac$ and $ay$ are unexposed. The only triangles of $B$ through $ay$ are the wheel faces at $a$ and none can be added since both already use the only two possible tips $x,c$ in this clique and a new triangle on $ay$ would have to use $x$. This contradicts the four-clique restriction.

Thus $x$ is outside the wheel. Every rim vertex belongs to an isolated unit, since otherwise its degree in $W$ is at most four, counting its three wheel neighbors and possibly $x$. Choose a minimum cover on the wheel using three spokes at $y$. Pay also $xy$ if present and remove $y$ from $J(C)$. A four-cycle remains in an isolated unit at a rim vertex, since that unit cannot contain $y$. Any matching in the remaining graph uses at most two rim edges. A wheel packing of size two can avoid them, as the remaining three or more faces include two nonconsecutive ones. Section 1 again gives a contradiction.

Suppose $P$ is a five-clique missing one edge. If $x$ lies in the central triangle, take a four-clique of $P$ containing it. In the opposite face only the edge of the central triangle can be exposed in $B$. No exposure of that face can be added on restoration. If instead $x$ is one of the two nonadjacent tips, the other four vertices form a four-clique with no exposure outside those five vertices, even after restoring $D$. Missing an adjacency to $x$ in $W$ would leave all three edges at that nonneighbor unexposed in this four-clique. If all four see $x$, all six edges are unexposed in the resulting five-clique. Both alternatives are impossible.

Thus $x$ lies outside $P$. Pay the three edges of the central triangle. A matching in $J(C)$ can use only edges from the tips to the central triangle within $P$. An optimum packing there can avoid any such matching. Use each tip with two vertices of the central triangle, omitting distinct vertices for the two tips and omitting its matched neighbor when specified. This gives the contradiction of Section 1.

## 5. Attached units

Write $K$ for the central clique and $U_l$ for the units attached along edges $l$ of $K$. Each $U_l$ satisfies Lemma 3. When there is just one attachment the center satisfies it too. When $K$ is a four-clique, its attachment edges are pairwise intersecting. Three forming a triangle would already cover all central faces when paid in the attached units, contradicting near-tightness. The only remaining shapes are two five-cliques sharing one edge, or a four-clique with two or three five-cliques attached along edges of a star.

For two five-cliques with common edge $ab$, choose minimum covers paying $ab$ in both, placing $a,b$ in the triple in each. This saves one on the sum of the separate cover sizes, as required for a minimum cover of $P$. Remove $a$ from $J(C)$ and pay $xa$. The remaining graph contains a four-cycle. For any matching there, at least one of the two units contains no matching edge touching $b$. The matching inside that unit uses at most one edge on its three private vertices. Avoid this edge and $ab$ in that unit. In the other unit avoid its matching. These optimum packings are edge-disjoint, giving the extra-spoke contradiction.

Finally let the four-clique be $a,b_1,b_2,b_3$, with attachments along $ab_1,ab_2$ and possibly $ab_3$. Pay the shared edge in every attached unit, using a triple containing its two ends, and cover the central clique by $ab_1,b_2b_3$. This again saves one. Pack the central face $b_1b_2b_3$, avoiding every attached edge. The only possible location of $x$ inside $P$ is $b_3$, when that vertex is in no attachment.

Pay also $xb_1$ and remove $b_1$ from $J(C)$. If $x$ lies outside $P$, the remaining matching avoids the packed central face because $b_2b_3$ is paid. If $x=b_3$, it avoids that face since the spoke $xb_2$ has already been paid and both $b_1,b_2$ are removed from the link. A four-cycle remains in the first attachment. Indeed the only deleted vertex there is $b_1$, chosen in the triple. Every attached five-clique can avoid its matching independently of the central face. This gives the last contradiction.

Thus the asserted slack bound holds. The packing bound follows from $2h-1-|D|\le\tau(W-D)\le2\nu(W-D)-2$ and integrality. $\square$

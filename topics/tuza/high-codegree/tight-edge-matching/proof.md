# Edges in six four-cliques form a matching

Let $G$ be a finite simple graph minimal under edge deletion among counterexamples to Tuza’s inequality $\tau(G)\leq2\nu(G)$ with maximum degree at most eleven and at most five triangles through each edge. Here $\nu$ is the maximum size of an edge-disjoint triangle packing and $\tau$ is the minimum number of edges hitting all triangles. Let $T$ be the set of edges contained in six four-cliques.

**Theorem.** $T$ is a matching. Each of its edges joins a vertex of degree eleven to a vertex of degree at least nine. Consequently $10|T|\leq |E(G)|$.

## Endpoint records

The [house exclusion](../missing-path/README.md) implies that every edge in $T$ has five common neighbors inducing $K_{2,3}$. Fix such an edge $01$. Label the part of size three $B=\{2,3,4\}$ and the part of size two $A=\{5,6\}$. In a minimal counterexample each edge is in at least two triangles. For an edge with exactly one triangle, mark the edge, pack its triangle, and select the other two edges. An edge in zero triangles can be deleted for free.

For each of $0,1$ record its private graph on at most five further neighbors and the private neighbors of each tip. The two private sets are disjoint since $01$ already has five pages. The book number restricts the numbers of private parents of tips in $B$ to at most two, and of tips in $A$ to at most one. At a private vertex the sum of its private degree and its number of tip contacts lies between two and five, accounting for all triangles on its spoke. Empty slots pad each site. Each endpoint’s *entire induced closed neighborhood* is fixed by a site and its common core. This is why counts of four-cliques through **every** edge touching an endpoint, including those to private vertices, can be read there.

We use the [single-center and two-center reduction](../missing-fork/proof.md) with this core and the twelve tip permutations in $S_3\times S_2$. The certificate criterion requires an edge-disjoint packing $P$, marks $M\ne\varnothing$ and a selection $X$ with $E(P)\subseteq M\cup X$, $|X|\leq2|P|$ and every triangle through $M$ hit by $X$. Deleting $M\cup X$ permits extending a packing by $P$ and a cover by $X$, contradicting minimality. The site routines expand each price into a packing and selection and use only free core spokes. As the two private sets are disjoint, the two extensions are compatible; every triangle on an endpoint mark is in its known neighborhood. [Complete verifier](check.py)

Of 73,032 canonical single sites 37,640 have a reduction at one center. The checker verifies 20,451 core templates, expands 36,241,408 local costs, and tests every relative tip orientation for each pair of the remaining 35,392 sites. Of $12(35{,}392)^2=15{,}031{,}123{,}968$ ordered comparisons, 623,858 have no compatible template. Simultaneous tip relabeling, private relabeling and interchanging centers leave 110,811 pairs. In 10,692 pairs there is already a five-vertex common graph with six edges and degree sequence different from $(2,2,2,3,3)$. A seventh edge would also violate the bound. This excludes those pairs by the earlier classification. [Catalogue reconstruction](review/catalogue.py)

For each of the 100,119 remaining pairs and for each further spoke $cz$ at an original center, count the edges on $N(c)\cap N(z)$. These are exactly the four-cliques containing $cz$. In 99,407 pairs neither endpoint has any second edge in $T$. There are 704 pairs with one additional such spoke and eight with two. Thus 712 pairs could witness a failure of the matching property. A scan confined to common tips misses three pairs in which the additional spoke goes only to a private vertex. All three are included here.

For 704 of these 712 pairs the data give explicit packings and selections in the two endpoint neighborhoods. All spent edges outside the selection are spokes of the original centers. The selection hits every triangle at these centers and costs exactly twice the packing size. The records cover a different partition of the 712 from the partition by number of additional spokes. [Literal two-center certificates](two-center/README.md)

## Reading the same center from the second edge

In each of the eight residual rows exactly one further spoke at the endpoints belongs to $T$. It joins an original center $c$ to a tip $a\in A$. Write $x$ for the other endpoint. The triangle $cxa$ has common-neighbor triple $B$. Reroot the whole investigation at the edge $ca$. Since $cx$ is another edge in $T$ touching $c$, its pair of sites must also occur among the eight residual rows. The induced link of $c$ has to agree in both records. We distinguish the roles of $x$ and $a$ and swap them when comparing the two readings.

One exact test encodes a link with distinguished ordered vertices by listing the peer, the other distinguished vertex, an ordering of the three vertices of $B$, the remaining common vertex of the root edge, and an ordering of the private vertices. The minimum adjacency word over all such orderings together with the link order is a complete invariant for this comparison. The triple $B$ is itself determined by $cxa$. Six pairs have no reverse occurrence. Rows 413 and 26625 can occur only with a second copy of themselves. The [overlap checker](overlaps.py) derives these matches from the two-center keys. The independent review instead tests graph isomorphisms with the two root roles exchanged.

For each of the last two rows amalgamate both copies along the full closed neighborhood of $c$. In addition to $B$ and $c$, the two other centers $x,a$ have exactly one common private neighbor $q$ outside this neighborhood. All five pages on $xa$ already occur in each record. Hence both readings identify $q$, and all remaining vertices outside the shared closed neighborhood on the two sides are distinct. Enumerate all automorphisms of the link at $c$ interchanging $x,a$ and preserving these incidences. Discard any gluing that would change the neighbor set or add an edge inside the prescribed link of one of the three centers. This covers every ambient graph: the prescribed links determine every adjacency on a single star, and unknown edges between exclusive vertices on different sides cannot create a further triangle on a marked spoke.

For row 413 this gives three forced graphs after deduplicating equal edge sets; for row 26625 it gives one. Their packings and selections have sizes $(14,28),(16,32),(14,28)$ and $(15,30)$. Every spent unselected edge touches one of $c,x,a$, and every triangle on such an edge is hit. Thus all four graphs give reductions. There is no remaining pair in which a second edge of $T$ touches an endpoint of $01$. This proves that $T$ is a matching. [Four final certificates](certificates/glued.json)

The degrees of both original centers are fixed in every pair. The 99,407 pairs in which the root is isolated in $T$ have degree counts as follows.

| Unordered endpoint degrees | Pairs |
|---|---:|
| $(9,11)$ | 971 |
| $(10,11)$ | 115 |
| $(11,11)$ | 98,321 |

The [endpoint-degree refinement](endpoint-degrees/README.md) eliminates the first two rows and gives a stronger counting bound. The catalogue alone gives endpoint-degree sum at least twenty. Since its endpoints are disjoint from those of every other edge of $T$, the sum over $T$ is at most the total degree $2|E(G)|$. This proves the numerical conclusion.

## Common neighborhoods of triples

Fix any three distinct vertices and let $H$ be their induced common-neighbor graph. Each $H$-edge has at most two $H$-pages by the book number. If it has two, its five ambient common neighbors already contain the six crossing edges between the fixed triple and the two pages, so it belongs to $T$ by the [six-edge bound](../three-missing/README.md). Doubly covered edges of $H$ therefore form a matching. Each triangle of $H$ can share at most one edge with another triangle, and on that edge there is at most one other triangle. Thus every component of triangles joined along shared edges is a single triangle or a pair sharing one edge. In any chosen family of $t$ triangles, the number $i$ of edges used twice is at most $t/2$. The number of edges used once is $3t-2i\geq2t$. The earlier [all-degree boundary inequality](../../triple-neighborhoods/README.md) applies without the degree-eleven bound.

A single $K_{2,3}$ common graph could still occur on an isolated member of $T$. This theorem confines that possibility and leaves the general book-five case open.

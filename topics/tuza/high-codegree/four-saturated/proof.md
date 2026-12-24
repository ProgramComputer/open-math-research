# Five-cliques require four saturated edges

For a finite simple graph $G$, let $\nu(G)$ be its maximum number of edge-disjoint triangles and $\tau(G)$ the fewest edges meeting all triangles. [Tuza’s question](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le 2\nu(G)$. Assume a violation minimal under deleting edges, with maximum degree eleven or less and at most five triangles through an edge. A saturated edge belongs to five triangles.

We prove that **each five-clique contains at least four saturated edges**. The [previous one-edge result](../five-clique-saturated-edge/proof.md) covered the case where the exterior neighborhoods of the five vertices share no edges. We allow them to overlap. The key is to forbid shared exterior edges in simultaneous packings while continuing to cover all the triangles they form with a clique vertex.

## Why local purchases suffice

Suppose $P$ is a nonempty packing and $X$ meets every triangle sharing an edge with $P$. Delete the union of the packed edges. A packing in the remainder extends by $P$, and a transversal extends by $X$. Thus $|X|\le 2|P|$ would contradict minimality. In particular every edge belongs to at least two triangles. Delete an unsupported edge without cost. For an edge with a unique triangle pack that triangle and buy its other two edges.

Fix a five-clique $C$ with at most three saturated edges. By [the earlier bound](../five-clique-saturated-edge/README.md), at least one is saturated. For each exterior vertex adjacent to two or more vertices of $C$, record those neighbors as its contact. Contacts have size at most three by [the five-clique intersection theorem](../six-minus-edge/README.md). A triple cannot occur twice because its triangle already has two common neighbors in $C$ and [at most three in all](../three-common-neighbors/README.md). Each pair occurs in at most two contacts, with equality exactly for saturated edges. Each center of $C$ has at most seven exterior neighbors.

The [clique and page test](../five-clique-pages/proof.md) supplies reductions on the following portion of the [contact census](../five-clique-pages/verification.md). The independent replay also generates and tests the families directly.

| Saturated edges | Orbits of contacts | Reduced by that test | Remaining |
| ---: | ---: | ---: | ---: |
| 1 | 219 | 207 | 12 |
| 2 | 559 | 517 | 42 |
| 3 | 996 | 877 | 119 |

## Avoiding conflicts between centers

For each remaining family the core consists of all clique edges and all edges joining centers to their contacts. Take as core triangles the clique triangles and the triangles on two centers and a contact. A template gives a nonempty packing $P_0$ of core triangles and a purchase $X_0$ of core edges hitting every core triangle. The [certificate](templates.json) labels centers from 0 to 4 and contacts from 5 in list order. All triangles and purchased edges are explicit.

Let $D_i$ be the graph induced on the exterior neighbors of center $i$. Call its edges rims and the edges from $i$ to its vertices spokes. A rim is shared if both endpoints also see some single other center. In each $D_i$ we allow a matching $M_i$ and edge-disjoint triangles $K_i$ avoiding that matching. **Neither may use a shared rim.** Cone the matching to $i$, and pack the triangles of $K_i$ as they stand. Endpoints of the matching must avoid spokes used by $P_0$. These rules make the entire packing edge-disjoint. The only possible common edges of two exterior graphs are precisely the forbidden rims.

Buy every packed rim. This costs one per matching edge and three per exterior triangle. Buy further spokes meeting every triangle at $i$ whose rim is unpurchased and which uses a packed spoke, unless $X_0$ already covers it. The additional charge at $i$, after subtracting twice the new packing size, is

$$
p_i=|K_i|-|M_i|+\text{number of further spokes bought}.
$$

Every triangle with a packed clique edge belongs to the core. Every triangle with a packed spoke lies either in the core or at that center over a rim. A triangle with a packed rim is covered by that rim, regardless of the third vertex. Thus we need only find a template and choices at the five centers with

$$
|X_0|-2|P_0|+\sum_{i\in C}p_i\le 0.
$$

## Complete finite check

Represent each exterior neighborhood by seven named slots, padding with isolates. Enumerate all $2^{21}$ graphs on the slots up to permutations preserving the incidence with the four other clique vertices, up to renaming those four. Adjoin the other four centers and all known incidences to recover the complete link of $i$. A live link vertex has degree from two to five. The neighbors of a link vertex span at most five edges, by the [four-clique incidence bound](../five-four-cliques/README.md). For adjacent link vertices with common link neighborhood $A$, the [triangle bound](../three-common-neighbors/README.md) gives $|A|\le3$. The incident four-cliques of their edge include one with $i$ for each vertex of $A$ and one for every edge inside $A$, so $|A|+|E(A)|\le5$. Four-cliques in the link must be vertex-disjoint by the five-clique intersection theorem.

We may discard a link if a packing using **only that center and its link** gives a reduction. The program checks the actual purchases on every unpaid packed spoke and buys every packed rim. There is no simultaneous packing in this step, so use of a shared rim is harmless. No assertion that this test finds every reduction is needed.

For a remaining graph, fix $K_i$, remove its rims, and fix the set $S$ of purchased spokes including those prepaid. In the residual graph on the vertices outside $S$, each previously occupied spoke must be isolated. Every matched endpoint outside $S$ must also be isolated there, except that the matching may use an entire isolated edge. Indeed any other incident edge would yield an uncovered triangle. Take every allowed isolated edge and a maximum matching on the purchased or isolated vertices, avoiding previously occupied spokes and shared rims. The choices are disjoint and minimize the charge for fixed $K_i,S$. The program enumerates the exterior triangles by increasing index and minimizes over all supersets of the prepaid spokes.

For each center retain its vector of minimum charges across the templates, including all contact labelings. Replacing a vector by a coordinatewise larger one can only make the target harder. For each product of maximal vectors at least one template satisfies the displayed inequality. The replay can close a whole group of choices when one template succeeds even at the largest possible remaining charges. This test even permits incompatible choices of the five neighborhoods, so it includes every actual completion. The [reproduction record](verification.md) identifies the exact files and the [independent reconstruction](review/README.md).

This excludes all 173 residual patterns. Finally, distinct five-cliques are edge-disjoint, so counting incidences with saturated edges proves the factor-four bound on their number.

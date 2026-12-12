# Four-cliques containing a fixed triangle

**Proposition.** Suppose a finite simple graph $G$ is an edge-minimal counterexample to Tuza’s inequality, has maximum degree at most eleven, and has at most five triangles on each edge. Each triangle of $G$ belongs to at most three four-cliques.

Write $\nu(G)$ for the maximum size of a packing of edge-disjoint triangles and $\tau(G)$ for the minimum size of an edge set meeting every triangle. Edge-minimality means that $\tau(G)\gt 2\nu(G)$ and that every proper edge-subgraph satisfies the reverse weak inequality. The degree and book bounds pass to subgraphs. [Tuza’s original problem](https://doi.org/10.1007/BF01787705)

## Packing and covering

Suppose a nonempty packing $P$ and a set $X$ of at most $2|P|$ edges meet the following condition. Every triangle containing an edge used by $P$ meets $X$. Delete all edges used by $P$ to form $H$. A packing of $H$ extends by $P$, and a cover of $H$ extends by $X$. It follows that

$$
\tau(G)\le\tau(H)+|X|\le 2\nu(H)+2|P|\le 2\nu(G).
$$

We call such a pair a reduction. In particular, every edge of $G$ lies in at least two triangles. One may delete a triangle-free edge. For an edge in just one triangle, pack that triangle and select its other two edges. This is the edge-reduction form of the packing–covering argument. [Puleo](https://doi.org/10.1016/j.ejc.2015.03.006)

## The three neighborhoods

Fix a triangle with vertices $c_0,c_1,c_2$. A common neighbor extends it to a four-clique. Each of its edges already has the third center as a common neighbor, so there are at most four further common neighbors. Suppose there are four, called tips. An earlier reduction shows that the tips are independent. We also use the earlier bound of five four-cliques per edge. [Independence theorem](../independent-four-pages/README.md) · [Four-cliques per edge](../five-four-cliques/README.md)

The other neighbors of each center form its private set. Each set has at most five vertices, and the three sets are disjoint. Indeed, each pair of centers already has five common neighbors. Two further restrictions follow.

- A tip sees at most three private vertices at any one center. The two other centers already supply two triangles through that center–tip edge.
- Its total number of private contacts at the three centers is at most eight. It has three center neighbors.

The complete neighborhood of one center is determined by the adjacencies from its private set to the tips and the edges within its private set. Pad to five private slots and sort the four-bit contact masks. A real private vertex has degree between two and five in the center link, by edge-minimality and the book bound. A zero-degree slot represents padding.

A single-center reduction discards many configurations before gluing. Choose center spokes to vertices in $Q$. If the edges of the link outside $Q$ form a matching extendible to a nonempty matching $M$ of size at least $|Q|$, pack the centered triangles on $M$ and buy their rims as well as the spokes at $Q$. Every triangle at the center is covered. All packed edges away from the center are bought. This is a reduction. Independently one may discard a link in which the neighbors of a link vertex span more than five edges, since those edges give four-cliques on its spoke. The checker enumerates all padded links, tests the full matching condition and keeps 862,060 labeled encodings.

## Gluing three local packings

The shared core consists of the central triangle and its twelve edges to tips. Use a packing and purchases in this core. All core triangles that meet the packing must be covered. A center–tip spoke carries two bits of boundary information. It is blocked if the core packs it or if it belongs to an uncovered core triangle. It is paid if the core purchases it. The checker reconstructs and validates each of the 3,904 core choices directly.

At a center, consider the graph on that center, its tips and its private neighbors. Every non-core triangle there uses at least one private vertex. Pack local triangles avoiding the blocked spokes. In the ordinary calculation, buy each packed rim away from the center. Cover every local triangle incident to a locally packed edge or to a blocked spoke. The cost is the number of additional purchases minus twice the number of locally packed triangles. Additional purchases may include old spokes. The table computes an attainable cost by listing all local edge-disjoint packings and branching on the edges of each remaining triangle to cover.

A second calculation chooses one tip $t$ and one of the three centers. At that center, rims joining $t$ to private vertices may be packed and left unpaid. Cover the local triangles through these unpaid packed rims. In each of the other two neighborhoods buy every existing contact from $t$ to its private set. In addition, buy every edge from $t$ to a neighbor outside the three center neighborhoods. If $h_i$ is the number of contacts to $t$ in private set $i$, the last purchase costs at most

$$
8-h_0-h_1-h_2.
$$

To see that these purchases suffice, let $tp$ be an unpaid packed rim and consider a third vertex of a triangle on it. A vertex in its own wing is handled by the local cover. A private vertex in another wing is handled by the required purchase at $t$. A vertex outside the three neighborhoods is handled by the last purchase. Only its own center can be adjacent to $p$, and the tips have no edges between them.

The blocked spokes make the four packings edge-disjoint. An uncovered core triangle cannot meet a new packed spoke, and every wing triangle meeting a packed core spoke is covered. All other unpaid packed edges meet the obligations just described. Hence a nonpositive sum of the core and wing costs, including the exterior purchases when required, gives a reduction. Each core choice has a nonempty packing or a nonempty purchase. If the total deficit is nonpositive, this ensures a nonempty packing.

## Partition and finite certificates

If all tips have at most seven private contacts, use the first product below. Otherwise name a tip with eight contacts first. Its three counts are $2,3,3$ after permuting the centers. Order the three other tips by their total contact counts. If two tips have eight common private contacts, they have identical eleven-vertex neighborhoods. The three centers form a triangle, and each of the eight other common neighbors is adjacent to exactly one center. The degree-eleven false-twin reduction excludes this configuration. These are all the extra restrictions in the second product. [False-twin theorem](../false-twin-triangle/README.md)

| Domain | Decision nodes | Residual boxes | Products in the residual boxes | Isomorphism classes of residual triples |
| --- | ---: | ---: | ---: | ---: |
| Every tip has at most seven private contacts | 31,767 | 266 | 44,064 | 36 |
| A designated tip has eight private contacts | 44,637 | 54 | 1,090 | 45 |

The sparse product starts all three factors at their full raw domains. The designated-tip product starts its factors at the raw domains with two, three and three contacts to the first tip. Each terminal product either violates an admissibility condition, has an attainable reduction cost at most zero, or is included in the displayed residual boxes. For a split, partition the three sets by their actual coordinate values. Every combination of values for which the rule does not establish the conclusion must occur as a child. This proves coverage inductively. The independent product checker recomputes the wing types, prices, partitions and children. To identify residual triples up to symmetry, apply the same permutation of tips to all wings, allow independent relabelings of private slots and permute the three centers. [Product rule, data and independent replay](product-review/README.md)

The second finite certificate accounts for edges between private sets. A decision is a list of untested edges. Its children represent the case in which all are absent and the cases in which the first present edge is each successive list entry. At a terminal node, a forbidden degree or book count rules out the branch, or the certificate gives an explicit packing and purchases. Conditional purchases buy specified cross edges when present. Insurance at a named tip buys its edges to as yet unseen neighbors, at cost at most eleven minus its known degree. The local program checks that all packed triangles exist, that no two share an edge, and that the budget fits even at the upper bounds on conditional purchases.

For each unpaid packed edge the checker tries every named third vertex and one additional vertex representing any unseen neighbor. If the corresponding triangle is consistent with the known edges, nonedges and degree/book bounds, it must meet a purchased edge. This test suffices because any actual unhit triangle has exactly one third vertex. It also handles a third vertex that requires two previously unknown edges. Replaying every residual tree completes the finite step. [Literal checker and verification record](verification.md)

The cases cover every possible triangle with four common neighbors. In each case a reduction contradicts edge-minimality, proving the proposition. Consequently the common neighbors of each edge induce a graph of maximum degree at most three. For an edge with endpoints $u,v$ and a common neighbor $w$, the neighbors of $w$ in that induced graph are exactly the common neighbors of the triangle on $u,v,w$.

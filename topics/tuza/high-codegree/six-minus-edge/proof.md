# Five-clique intersections under the degree-eleven and book-five bounds

Write $\nu(G)$ for the maximum number of edge-disjoint triangles and $\tau(G)$ for the minimum number of edges meeting every triangle. Let $G$ be a finite simple graph with $\tau(G)\gt 2\nu(G)$, minimal under edge deletion among counterexamples. Assume $\Delta(G)\le11$ and that each edge belongs to at most five triangles. We prove that every edge of $G$ belongs to at most one five-clique. [Tuza’s problem](https://doi.org/10.1007/BF01787705)

## From the six-vertex exclusion to the theorem

Suppose two distinct five-cliques share an edge. If they share exactly two vertices, either clique supplies three common neighbors of the shared edge, giving six in all. If they share exactly three vertices, the shared triangle has four distinct common neighbors. The previous triangle bound excludes this. If they share four vertices, their union induces either a six-clique or a six-clique missing the edge between the two additional vertices. Six-cliques were excluded previously. It therefore suffices to exclude the last graph. [Triangle bound](../three-common-neighbors/README.md) · [Six-clique exclusion](../six-clique-incidence/README.md)

## The possible neighborhoods of four centers

Let $C$ consist of four pairwise adjacent centers. The two tips are nonadjacent and adjacent to every vertex in $C$. For any distinct centers $i,j$, the two other centers and the two tips are common neighbors of $i,j$. They induce a four-clique missing its tip edge, so their five edges give five four-cliques through $ij$. The earlier bound of five four-cliques on every edge shows that a further common neighbor is adjacent to none of those four vertices. The book bound permits at most one such neighbor. Call it the spike on $ij$, when present. Spikes on different edges are distinct. [Four-cliques through an edge](../five-four-cliques/README.md)

The spikes specify a simple graph $S$ on the four centers. Every other vertex adjacent to a center is either in the six-vertex core or is adjacent to just one center. Each center has five neighbors in the core, leaving at most six further neighbors. For a center with $s$ incident spikes, place those spikes first among six slots and use the remaining slots for its other exterior neighbors. Each of the latter vertices may meet neither, either, or both tips. There are at most two exterior contacts per center–tip pair, since the other three centers already make three triangles on that edge. The internal edges among the six slots are arbitrary subject to the graph bounds. Isolated unused slots are padding. A real center spoke lies in at least two triangles in a minimal counterexample, by the reduction below.

There are eleven possible isomorphism types of $S$. The certificates use the six pair bits $01,02,03,12,13,23$ in that order, starting with the least significant bit. The masks $0,1,3,7,11,12,13,15,30,31,63$ give one representative of each type. Trying all permutations of the four center labels checks completeness directly.

## A packing and cover in the ambient graph

A nonempty triangle packing $P$ and a set $X$ of at most $2|P|$ edges give a reduction if $X$ hits every triangle sharing an edge with $P$. Indeed, delete the edges of $P$ to obtain $H$. A packing of $H$ extends by $P$ and a cover of $H$ extends by $X$, so

$$
\tau(G)\le\tau(H)+|X|\le2\nu(H)+2|P|\le2\nu(G).
$$

This contradicts the choice of $G$. A triangle-free edge may be deleted directly. On an edge in a unique triangle, pack the triangle and buy its two other edges. This proves the two-triangle lower bound used for the domain. [Local reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006)

For the nonempty spike graphs, choose a packing and purchases on the six original vertices, with additional choices on the triangles $ijs_{ij}$ for the spikes $s_{ij}$. Treat these as the core triangles. Core triangles that meet the core packing must be covered. At each center, record the following data about its spokes to the two tips and its incident spikes.

- $O$ consists of the spokes occupied by a core packing triangle.
- $B$ consists of $O$ and all spokes of this center on an uncovered core triangle.
- $F$ consists of the spokes already purchased.

The wing at a center consists of that center, the two tips and its at most six further neighbors. Include all actual edges among them. Choose an edge-disjoint packing of wing triangles avoiding the spokes in $B$. Buy all packed wing edges away from the center. With purchases on $F$ already paid, cover the remaining wing triangles that meet a locally packed edge or a spoke in $O$. Wing triangles through a spoke in $B$ outside $O$ need coverage only when they meet another packed edge. The spoke on that missed core triangle stays unused.

These choices compose. Two wings have at most the tips and one spike in common. There are no edges among these shared vertices. Only boundary spokes can be shared between a wing packing and the core packing, and those occupied by the core are unavailable. All packings are therefore edge-disjoint. Every packed edge away from the centers is purchased. For an unpaid packed edge incident to a center, all possible third vertices lie in its known neighborhood. A triangle there either contains a second center, in which case it is a core triangle, or belongs to that center’s wing. The definition of $B$ prevents a wing packing from meeting a missed core triangle; the definition of $O$ covers the converse interaction. Thus the purchases hit every triangle required by the reduction, even when edges between different private sets or to other vertices are unknown.

The wing price is its number of additional purchases minus twice the number of its packed triangles. For fixed $O,B,F$, enumerate the legal packings. For each packing, pay its required rims and branch on the three sides of an uncovered triangle to minimize the remaining purchases. Each price so obtained is attainable. A nonpositive sum of the core deficit and the four wing prices supplies the budget for the reduction. Each core template has a nonempty packing or purchase. A nonpositive combined deficit then forces a nonempty total packing.

## Finite covering argument

The link of a center determines whether one of the earlier single-center reductions already applies. Otherwise the finite check keeps it as a possible wing. Within a group of wings, taking the maximum attainable price at each boundary gives an upper bound valid for every member. Replacing a price vector by a componentwise upper bound preserves a sufficient budget. Applying this comparison on the actual incident spike permutations allows the four center neighborhoods to be tested in products.

Each internal product-certificate node either partitions one factor into two parts or partitions factors by the actual prices requested by a core template. For the latter split, all combinations with nonpositive sum are certified by the template. Every positive-sum combination must have a descendant with those exact factor restrictions. The finite verifier checks these inclusions and strict descent, and checks each terminal budget. Only center permutations preserving $S$ may identify two nodes.

| Spike graph | Masks | Check |
| --- | --- | --- |
| Empty | 0 | Two core templates and two exceptional assemblies. The two completion trees have 15 and 37 packing-and-cover leaves. |
| One through five edges | 1, 3, 7, 11, 12, 13, 15, 30, 31 | Nine product certificates with 838 decision nodes in total. |
| Complete | 63 | 181 explicit core templates and a product certificate with 1,327 nodes. |

In the empty case the two exceptional assemblies have both tip neighborhoods completely determined. Decisions on cross edges partition their ambient completions by the first present queried edge or by the absence of all queried edges. Each terminal checks a literal packing and cover against every possible third vertex, including an unseen vertex. The other ten cases use the wing composition above throughout. The accompanying verification record gives the separate computations and reviews. [Empty spike graph](unspiked/README.md) · [Nine mixed spike graphs](review-mixed/README.md) · [Complete spike graph](six-spikes/README.md) · [Verification](verification.md)

Every six-clique missing an edge would therefore supply a reduction. The intersection argument proves the theorem. Equivalently, the five-cliques of a minimal counterexample in this class form a hypergraph whose distinct edges meet in at most one vertex.

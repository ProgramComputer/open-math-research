# A simultaneous diamond selection

Let $G$ be an edge-minimal counterexample to Tuza’s inequality in the class of finite simple graphs of maximum degree at most eleven and book number at most five. Write $c(e)$ for the number of four-cliques containing $e$. Earlier reductions give $c(e)\le6$. The edges with $c(e)=6$ form a matching $T$ of degree-eleven endpoints, and their common neighbors induce $K_{2,3}$. Call such an edge tight. [Matching theorem](../tight-edge-matching/README.md) · [Endpoint degrees](../tight-edge-matching/endpoint-degrees/README.md)

For each edge in five four-cliques request one omission, and for each tight edge request three. A request may use any four-clique containing its edge. We prove that distinct requests can be matched to distinct four-cliques.

## Assigning the demand to vertices

Let $L_v$ be the subgraph induced on the neighbors of $v$. Each triangle of $L_v$ corresponds to a four-clique at $v$. For any subset $U$ of the requesting neighbors of $v$, let $h_v(U)$ count the link triangles meeting $U$. A neighbor $x$ is in exactly $c(vx)$ link triangles. Each vertex of $L_v$ has degree from two to five: an edge with zero or one page gives an immediate packing–cover reduction, and the book bound supplies the upper limit.

At an endpoint of a tight edge put six units of local demand on its tight spoke. Put two units on each spoke in five four-cliques as an initial choice. A vertex outside the endpoints of $T$ is exceptional if some subset of its requesting neighbors has initial demand greater than $h_v(U)$. We prove the following local facts by finite enumeration below.

1. At an exceptional vertex, $h_v(U)\ge7|U|/4$ for every $U$. No edge in five four-cliques joins two exceptional vertices.
2. At every other vertex, start with the initial demand and add one quarter on each spoke in five four-cliques going to an exceptional vertex. For every subset $U$, the sum of these demands is at most $h_v(U)$.

Give an exceptional vertex $7/4$ on each of its requesting spokes. Now every edge in five four-cliques has total local demand four over its two ends. An edge with one exceptional end gets $7/4+9/4$, and every other such edge gets $2+2$. The two ends of a tight edge contribute twelve.

Let $A$ be any subset of requesting edges, and let $N(A)$ be the four-cliques touching $A$ along an edge. Apply the local inequalities at every vertex using just the spokes corresponding to $A$. A clique in $N(A)$ can contribute to the sum of the $h_v$ at most four times, once per vertex. Consequently

$$
4|N(A)|\ge4|A\setminus T|+12|A\cap T|.
$$

Make one copy of each edge in five four-cliques and three copies of each tight edge. The inequality is Hall’s condition for the copies, since a subset of copies has the same neighbors as its supporting edges and at most the total multiplicity on that support. Assign each copy a distinct clique and omit that edge in the assigned clique. Each unassigned clique may omit any edge. This proves the diamond selection. For the injection formulation, properly edge-color the bipartite incidence graph of the selected clique–edge pairs using five colors by the bipartite edge-coloring theorem. Each clique has degree five, the other degrees respect the two capacities, and each color class is a matching.

## The local inequalities

A local reduction consists of edge-disjoint triangles $P$ and at most $2|P|$ selected edges $X$. The packed edges outside $X$ are the marks. The checker requires at least one mark and verifies that every triangle on a mark meets $X$. Delete $X$ and all packed edges. A packing of the proper remainder can be enlarged by $P$, and its transversal can be enlarged by $X$. Thus such a certificate excludes the configuration from an edge-minimal counterexample. A marked spoke at a recorded center has a known list of pages. A mark elsewhere may also be certified by five distinct present pages, all covered.

### Ordinary components

Analyze connected components of links first. The triangle counts and the demand inequalities add over components. Consider a component with no vertex in six link triangles. Enumerate all connected simple graphs of orders three through eleven with minimum degree two and maximum degree five. Keep those in which no vertex is in more than five triangles. For each graph test all subsets of the vertices lying in exactly five triangles. Exactly 84 graphs have $h(U)\lt 2|U|$ for some $U$: six at order nine, fifteen at order ten and 63 at order eleven. Any such component is the entire link because a second component would need at least three vertices. Thirty of these 84 give literal reductions on one center. In each of the remaining 54 graphs direct counts over all 6,410 nonempty requesting subsets give $4h(U)\ge7|U|$. [Census](census.py) · [One-center certificates and paired reductions](bad-pairs/README.md)

At any requesting vertex of any of those 54 graphs the five adjacent link vertices induce one of four graphs with five edges: a bull, a four-cycle with a pendant edge, a triangle with a pendant path of two edges, or a five-cycle. This five-vertex graph is precisely the graph induced on the common neighbors of the graph edge joining the center to that requesting vertex. Its two endpoint readings must agree. Gluing two exceptional links in all relative orientations gives 25,760 pairs. In 12,493 an edge already has at least six common neighbors. All 13,267 others have explicit two-center reductions. This proves the assertion about edges between exceptional vertices.

For a component meeting the initial Hall inequalities, call a requesting role eligible if its common-neighbor graph has one of these four shapes. Temporarily give every eligible role an extra quarter. Enumerate all subsets $U$ that would fail with these weights and mark **every eligible role in each such subset**, taking the union over subsets. Among the ordinary components there are 2,317 marked graphs. Of these 1,527 have direct single-center reductions. The other 790 have order at least nine, so they are entire links. The checker recomputes all marked roles on each archived graph. If a one-center witness uses a component of a disconnected link, any additional link component has no edges to the first. The pages on a marked spoke from the first component are unchanged, and five-page witnesses elsewhere are complete in every extension.

### Tight endpoints

At a tight endpoint the rooted two-center catalogue supplies 98,321 pairs of endpoint degrees $(11,11)$ after the earlier exclusions, with 10,482 distinct encoded one-sided sites in the chosen orientations. Here the root requests six units, while the other requesting vertices initially request two. Exactly three encoded sites fail an initial subset inequality. Their four parent pairs have explicit two-center reductions. All remaining sites pass the initial inequalities. As before, add a prospective quarter on each eligible ordinary role, test every subset, and mark all eligible members of a failing subset. This marks roles in 1,391 sites. [Upstream catalogue](../tight-edge-matching/endpoint-degrees/README.md) · [Four initial exclusions](certificates/tight-exclusions.json)

### Paying the extra quarter

Glue each marked role to every exceptional neighbor having the same common-neighbor graph. At the shared edge, the private vertices on its two sides are disjoint. Relabel the five common neighbors in every allowed relative order and allow up to five private slots per side. Fixing a representative on the exceptional side and taking every compatible ordering on the other side covers all gluings. Unknown edges between the private sets are permitted. A contradiction to the book bound uses only edges already forced. Every other pair has a literal packing and selection with all unselected packed edges on the two center stars. The complete specified links expose all pages on these marks. [Pair and certificate checker](check.py)

| Other endpoint | Oriented pairs | Book contradictions | Literal reductions |
| --- | ---: | ---: | ---: |
| Ordinary marked role | 75,514 | 3,212 | 72,302 |
| Tight-endpoint marked role | 133,036 | 24 | 133,012 |

Thus no marked role can meet an exceptional vertex. For a subset passing the prospective quarter test, its actual demand is bounded by that test. For a subset failing the prospective test, every eligible role in it has been marked. None of those roles receives an actual extra quarter, so its initial inequality suffices. This proves the second local fact and completes the proof.

The theorem concerns how the four-cliques of a putative counterexample can overlap. A triangle packing and transversal establishing Tuza’s inequality for the full book-five class remain open.

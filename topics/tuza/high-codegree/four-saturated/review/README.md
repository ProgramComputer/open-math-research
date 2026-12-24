# Independent review of the four-edge lower bound in a five-clique

**Verdict.** I found no gap in the exclusion of a five-clique with exactly one, two or three edges that each belong to five triangles. This is an independent agent-assisted mathematical and computational review dated 24 December 2026. The hypotheses are a finite simple edge-minimal counterexample to Tuza’s inequality, maximum degree at most eleven, and at most five triangles on each edge. The [earlier result](../../five-clique-saturated-edge/README.md) excludes the case of zero such edges. Together the two results force at least four in each five-clique. [Tuza’s inequality for the whole class](https://github.com/ProgramComputer/open-math-research/issues/343) remains open. Formal verification is ⬜ None.

## Reproduction

Use Python 3.10 or later with the standard library and a C++20 compiler named `c++` or set by `CXX`. From this directory run

```sh
python3 -B run.py
```

Expect 173 case lines followed by `1711745872 maximal products covered in 2624007 blocks`. [The driver](run.py) reads the [literal templates](../templates.json) and compares the reconstructed page decisions with the [earlier data](../../five-clique-pages/classes.jsonl.gz). It builds [the local checker](check.cpp) in a temporary directory. The review reconstructs the link graphs and prices from scratch. The complete replay took 4 minutes 40 seconds with Python 3.10.18 and Apple Clang 21.0.0 on an Apple M1.

## Contact range and core check

An exterior vertex seeing four members of the clique would violate [five-clique intersection](../../six-minus-edge/README.md). A triple contact cannot recur because the triangle already has two common neighbors within the clique and [at most three in all](../../three-common-neighbors/README.md). Each clique edge already lies in three clique triangles. A pair occurs at most twice among the contacts. It occurs twice exactly when the corresponding edge lies in five triangles.

The driver chooses the triple contacts, then the set of one to three doubled pairs. This set must include every pair already present twice. It fills each doubled pair to capacity with two-vertex contacts and tries every subset of the other unused pairs. It permits at most seven contacts at a clique vertex. It groups families into orbits under all permutations of the five vertices.

| Doubled pairs | Labeled families | Orbits | Pass page test | Remaining orbits | Remaining labeled families | Core templates |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 16,440 | 219 | 207 | 12 | 500 | 92 |
| 2 | 50,040 | 559 | 517 | 42 | 2,760 | 550 |
| 3 | 94,830 | 996 | 877 | 119 | 9,680 | 2,068 |
| Total | 161,310 | 1,774 | 1,601 | 173 | 12,940 | 2,710 |

The driver tries each pair of edge-disjoint clique triangles. For each of the four remaining edges it tries every available page or no page. Assigned exterior vertices must be distinct. Buy both spokes of each assigned page. At an assigned vertex these spokes meet every page there, since two pairs in at most three vertices intersect. At each unassigned vertex every packed clique edge supporting a page must be bought. The driver tests the four within-part edges for every split into two and three vertices. This suffices by the [page argument](../../five-clique-pages/proof.md). Orbit sizes and decisions agree with the earlier census.

For the 173 remaining orbits the driver reconstructs each clique triangle and page. All 2,710 templates have a nonempty edge-disjoint core packing and a set of purchases meeting every core triangle. The actual packed and bought spokes give the two input sets at each center.

## Links and costs

Take one clique vertex as the center. Its link is the graph induced by its neighbors. An edge to the center is a spoke, and a link edge is a rim. The link consists of four other clique vertices and at most seven exterior slots. Each slot carries a four-bit mask of its neighbors among the other clique vertices. Zero represents a private vertex or unused padding. For each of 35 mask patterns the checker accounts for all $2^{21}$ labeled exterior graphs. A slot permutation is used only if it extends to a relabeling of the four clique vertices preserving incidence. For each image of a graph, the checker pulls the requested spoke sets back by that same permutation. It keeps the cost vector for every labeling.

Each actual neighbor has degree two through five in the link. A spoke in no triangle could be deleted. A spoke in one triangle would allow packing that triangle and buying its other edges. Within the link, the neighbors of a vertex span at most five edges by the [four-clique bound on its spoke](../../five-four-cliques/README.md). For a link edge with common link neighbors $A$, the triangle through the center gives $|A|\le 3$. The center and $A$ are common neighbors of the link edge in the ambient graph, so $|A|+|E(A)|\le 5$. Finally, two link four-cliques through a vertex would give two five-cliques sharing a spoke. These tests retain 20,685,442 labeled links.

The checker first tries a stand-alone reduction in the entire link. Every link edge is eligible here. This reduction must work by itself, and it never needs to coexist with another center’s packing.

If this test fails, the checker prices the exterior graph for each core template. **In the simultaneous reduction, a rim between exterior slots with intersecting masks stays in the coverage test and cannot enter any packing.** The slots would be neighbors of a second center too. The ban applies to matching edges and to all edges of packed rim triangles.

Write $O,F$ for the endpoints of occupied and bought spokes. Both sets start empty in the whole-link search. First choose any edge-disjoint family of $t$ eligible rim triangles and remove their edges. Then choose the full set $S$ of purchased spoke endpoints containing $F$. A matching of $m$ eligible remaining edges, coned to the center, must avoid $O$. Buy every packed rim. The extra purchases less twice the added packing size equal $|S\setminus F|+t-m$. Extra spoke sets are tested in order of increasing size. Each matching edge requires two vertices outside $O$. This bounds $m$ from above and lets the checker skip choices that cannot improve the best charge.

To maximize $m$, consider the remaining graph off $S$, including forbidden rims. Every vertex of $O$ outside $S$ must be isolated. Otherwise an unpaid triangle meets a packed spoke, and its rim cannot be matched at that occupied vertex. Any matched endpoint outside $S$ must also be isolated there, except for a possible edge to its mate. Thus every nonisolated matched endpoint outside $S$ belongs to a two-vertex component matched internally. Take each such component with an eligible edge. On the vertices of $S$ and the isolates outside $S$, excluding $O$, take a maximum matching of eligible edges. These choices suffice because every other rim touching a used spoke meets $S$. The checker computes the matching by leaving one vertex unmatched or pairing it with each eligible neighbor in turn.

The whole-link test requires a nonempty packing of nonpositive charge. Every packed rim is bought, and every triangle on a packed spoke lies in the cone over this full link. Thus a successful test already gives a reduction. It discards 18,507,945 labeled links. The remaining 2,177,497 go to the exterior calculation, which permits an empty local packing.

## Simultaneous choices

For each center the checker projects the costs onto the spoke choices in the current template list. It keeps coordinatewise maximal vectors. Every discarded vector is bounded above by one retained vector. Hence it suffices to verify the product of the five resulting sets. The test makes no assumption about consistency across different link graphs.

The driver takes the smallest sets first. At a partial choice it adds the core charge, the chosen costs and the largest remaining cost at each unchosen center. If this sum is nonpositive in some template coordinate, that template covers the whole block of completions. Otherwise the driver branches over every vector at the next center. At full depth a failure to find such a template stops the checker. The largest individual case (number 79 in the template file) has 91 templates and 1,699,641,504 products. Its maximal vector counts in center order are 24, 22, 17, 453 and 418.

The chosen matching avoids occupied spokes. A rim common to two exterior graphs was forbidden at both centers, so the packings combine without edge conflicts. Every packed rim is bought. A triangle on an unpaid packed clique edge lies in the core. A triangle on an unpaid packed spoke is either a core page or one of the local triangles just checked. Hence every triangle meeting a packed edge is covered. Deleting the packed edges leaves a proper subgraph. Its packing extends by the displayed packing and its cover extends by the purchases, contradicting edge-minimality.

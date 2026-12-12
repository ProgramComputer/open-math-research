# Independent review of the last 186 tight-edge pairs

**Verdict.** The final two-common-neighbor step excludes every member of the separately checked 186-pair residue. In combination with the preceding three-common-neighbor step, it rules out an edge in six four-cliques in an edge-minimal counterexample to Tuza’s conjecture with maximum degree at most eleven and at most five triangles through an edge. This is an agent-assisted mathematical and computational review. Lean or Rocq coverage is ⬜ None. The full degree-eleven, book-five case remains open.

## Graph correspondence

Let $xy$ be tight. Its five common neighbors induce $K_{2,3}$, its endpoints have degree eleven, and no other tight edge meets either endpoint. The two complete endpoint stars therefore determine a graph on seventeen vertices before any unrecorded edges between different private sides are added.

Choose $z$ in the independent three-vertex part of the common-neighbor graph, with two private neighbors at each endpoint. The two neighbors of $z$ among the five pages are labelled 3 and 4. The two other pages in the same part as $z$ are labelled 5 and 6. The full core labels are $x,y,z,3,4,5,6,p_1,p_2,q_1,q_2$, with the two $p$ vertices private to $x$ and the two $q$ vertices private to $y$. The full endpoint links retain every same-side edge, including contacts to pages 5 and 6 and edges within each pair of private vertices. The only undetermined core adjacencies are the four $p_iq_j$, giving sixteen possibilities.

Across all 186 predecessor pairs the reviewer reconstructed 544 such incidences, in agreement with the independent preceding-stage handoff. It suffices to fix one actual $z$ per pair. Each such witness specifies an actual page of the original input pair. The reviewer reconstructed every core after permuting the two endpoints, the two opposite pages, the two other pages and each of the two private pairs, then recovered six-bit attachment labels from the actual graph. The three remaining private neighbors on either endpoint side are ordered canonically using their complete induced graph and their contacts to six labelled old neighbors.

For each chosen page all sixteen cross choices are examined. A core may be discarded if an edge already has more than five distinct common neighbors or its known common-neighbor graph has more than six edges. If it has exactly six, the known graph must have the degree sequence $2,2,2,3,3$ of the full tight-page graph. A proper induced subgraph of $K_{2,3}$ has at most four edges. A second tight edge at $x$ or $y$ also contradicts the matching theorem. These are necessary conditions, so retaining additional impossible core graphs is harmless. There remain 2,948 admissible crosses across the 186 selected pages. Every one is present in the literal certificate.

## Combining three stars

Each center has its own outside set of at most three neighbors. The outside vertices of $x$ and $y$ are private by definition. An outside neighbor of $z$ adjacent to an endpoint would already be one of the labelled $p$ or $q$ vertices. Thus these three outside sets are disjoint and their vertices are adjacent to only their own center among $x,y,z$. The six anchors in each link, in checker order, are as follows.

| Center | Anchors |
|---|---|
| $x$ | $3,4,5,6,p_1,p_2$ |
| $y$ | $3,4,5,6,q_1,q_2$ |
| $z$ | $3,4,p_1,p_2,q_1,q_2$ |

Every centered triangle belongs to the core or has an outside vertex in precisely one of these sets. Unknown edges between different outside sets cannot enter a centered triangle.

The independent literal checker verifies a core packing and an edge selection covering every centered core triangle. Packed core edges away from the centers must belong to the selection. At each center let $B$ denote occupied anchor spokes and $F$ selected anchor spokes. In the graph of new link edges take any matching $M$ avoiding occupied anchors. Pack its cone triangles and select its edges. Choose private spokes $Q$ meeting every internal private edge outside $M$. Let $S$ contain the old anchors incident to any edge outside $M$ from a private vertex whose spoke is outside $Q$. All spokes in $S$ outside $F$ must then be purchased. This extension covers every new triangle, and its extra deficit is

$$
|Q|-|M|+|S\setminus F|.
$$

The three sets of available anchor spokes are disjoint as graph edges. Each wing introduces only new rims, and the matching avoids every already occupied spoke. Thus the three extensions are simultaneously attainable. Nonpositive final deficit gives an edge-disjoint packing $P$ and selection $X$ with $|X|\le 2|P|$. Every triangle containing a packed edge outside $X$ is covered since any such edge is incident to one of the three centers. All supplied core packings already contain at least five triangles. Deleting the packed and selected edges, invoking edge minimality and adding $P$ and $X$ proves the required reduction.

## Independent certificate and pivot enumeration

The preceding calculation's tentative costs were used to propose 11,436 numerical upper bounds across the chosen root cases. An independent search obtained an actual packing and a cover for every proposed bound. It enumerated centered core packings, the seven nonempty choices of edges from the central triangle, and the spoke obligations for every shared page at the three centers. Identical packings and selections within the same cross were collapsed, leaving 9,431 literal records. The [portable checker](verify.py) rebuilds each rooted core and checks its literal edges. It reads neither the tentative costs nor the producer's menus.

The distinct [wing-price implementation](costs.hpp) enumerates each matching and each selected private-spoke set. For each pair it derives the mandatory additional old spokes. A subset transform over old anchor masks minimizes the resulting integer price for every occupied and selected set. Six anchor columns and three private vertices may be canonically reordered to reuse price tables. The checker simultaneously relabels the two anchor masks.

The [pivot sweep](replay.cpp) separately enumerates zero, one, two and three actual outside neighbors. Present vertices have degree two through five in the pivot link. An edge in no triangle can be deleted, and an edge in precisely one triangle permits packing it and selecting its two other edges. The upper bound comes from the book condition. The six old anchor degrees are computed from each actual eleven-vertex core and checked after the new attachments. In each admissible completion, at least one literal yields nonpositive total deficit using the independently computed wing prices.

The compact counts at private orders zero through three were respectively 1, 56, 3,192 and 205,695. Counting the possible insertions of absent empty slots among the zero attachment masks gives 208,944 padded encodings. There were 1,201 anchor-and-private isomorphism classes for price evaluation, and zero uncovered completions on the 2,948 cross strata. [Literal records](literals.json.gz) · [Recorded replay](replay.txt)

From this directory, supply the sorted 100,119-row predecessor catalogue and the list of 186 original indices regenerated by the preceding independent step.

```sh
python3 -B verify.py --survivors "$catalogue" --remaining "$residual"
```

The outcome depends on the verified predecessor domain and graph constraints. The literal replay itself requires Python with integer bit counting and a C++20 compiler.

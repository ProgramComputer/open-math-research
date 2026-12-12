# A triangle in the common neighborhood of degree-eleven false twins

**Theorem.** Let $G$ be a finite simple edge-minimal counterexample to Tuza’s triangle packing–covering inequality. Suppose each edge belongs to at most five triangles and at most five four-cliques. Suppose two nonadjacent vertices $x,y$ have the same eleven neighbors. Their common neighborhood cannot contain a triangle $c_0c_1c_2$ such that each of its other eight vertices is adjacent to exactly one of the three centers.

For a center $c_i$, the edge $xc_i$ is already in two triangles with the other centers, so at most three of the eight remaining neighbors can be adjacent to $c_i$. The three group sizes are therefore $3,3,2$ up to order. Edges inside or between these groups are arbitrary. The ambient maximum-degree bound is needed in the motivating example to establish the exact twin neighborhoods. The lemma itself assumes those neighborhoods directly.

## The local reduction

Write $L=G[N(x)]$. In any graph, an edge-disjoint nonempty triangle packing $P$ and an edge set $X$ give a reduction if $|X|\le2|P|$ and $X$ hits every triangle containing an edge of $P$. Delete the packed edges. A packing of the remaining graph extends by $P$, and a cover of that graph extends by $X$. Edge-minimality then gives Tuza’s inequality for $G$.

In the constructions below, every packed edge of $L$ is selected. Every remaining unpaid packed edge is a spoke from an apex into $L$. An ambient triangle on that spoke lies entirely in the corresponding complete star, so the check holds for every graph extending the displayed neighborhood. The vertices outside both stars can have arbitrary adjacencies consistent with the hypotheses.

**One apex.** Buy the spokes at a set $Q$ of link vertices. Among the remaining vertices, take all isolated-edge components in $L-Q$ as matched rims. Then take a maximum matching on $Q$ together with the isolated vertices of $L-Q$. These matchings are vertex-disjoint. Cone each matched edge to $x$ and select the matched rims. A matched but unpaid spoke either has only neighbors in $Q$, or its only neighbor outside $Q$ is its matched partner. Every affected triangle is covered. The cost test requires at least $\max(1,|Q|)$ matched edges.

**Two apices.** Choose two nonempty edge-disjoint matchings $M_x,M_y$ in $L$. Their vertices may overlap. Cone them to their respective apices and buy all their rims. For each apex $a$, form $R_a$ from the edges incident to a vertex of $M_a$ after deleting both sets of matched rims. A vertex cover of $R_a$ buys one spoke at $a$ per chosen vertex. The resulting budget suffices if the minimum vertex-cover sizes of $R_x$ and $R_y$ sum to at most $|M_x|+|M_y|$. This criterion also covers edges affected at both apices. The verifier enumerates the matchings by leaving a vertex unmatched or pairing it with an available neighbor. To find a minimum vertex cover it branches on the two possible endpoints of an uncovered edge.

## Admissibility and symmetries

Each $v$ in the link has between two and five link neighbors, the number of triangles on $xv$. In an edge-minimal counterexample a triangle-free edge can be deleted. For an edge in a unique triangle one can pack that triangle and select its other two sides. The graph induced by $N_L(v)$ has at most five edges, since those edges are in bijection with the four-cliques on $xv$.

For each link edge $uv$, put $D=N_L(u)\cap N_L(v)$. The two apices and $D$ all form triangles with the edge. Choosing either apex and one element of $D$ gives $2|D|$ distinct four-cliques on $uv$. Each edge inside $D$ gives one further four-clique. Thus $2+|D|\le5$ and $2|D|+|E(L[D])|\le5$. No assumption about other common neighbors of $u,v$ is required. The verifier applies these twin conditions directly. It also counts the earlier one-apex comparison domain in a separate column.

A three-vertex graph is determined up to isomorphism by its edge count. The two three-vertex groups have edge counts $0\le i\le j\le3$ and the two-vertex group has $k$ edges, $k=0$ or $1$. This gives twenty normalized types. For each type, fix the first specified number of internal edges in lexicographic order. All $2^{21}$ choices of the $3\cdot3+3\cdot2+3\cdot2$ cross-group edges are allowed initially. Orbit enumeration uses only permutations within each group that preserve the fixed subgraphs and compatible exchanges of the two three-vertex groups and their centers. Every such permutation preserves admissibility and the existence of a reduction. Additional isomorphisms play no role.

| Stage | Orbits | Cross-edge encodings over normalized types |
|---|---:|---:|
| All | 2,107,552 | 41,943,040 |
| Twin-admissible | 245,516 | 5,128,781 |
| Reduced by the single-apex rule | 148,240 | 3,407,791 |
| Further reduced by the double-matching rule | 97,271 | 1,720,941 |
| Reduced by explicit literals | 5 | 49 |

The five remaining representatives lie in types $000,110,220$. Each literal has twelve packed triangles and 24 selected edges. The verifier checks every triangle touching the packing, checks edge-disjointness and verifies that all unpaid packed edges meet an apex. Two or three packed triangles in each literal lie strictly inside $L$ and have every edge paid. The five representatives and multiplicities are $(000,900862,36)$, $(110,1797558,4)$, $(110,1797589,4)$, $(220,1992486,1)$ and $(220,1992517,4)$.

## Application to the supported wing triple

For wing codes $(33342256,57658419,57658419)$, the core has centers $0,1,2$ and four independent tips $3,4,5,6$. The lower twenty bits of each wing give the five private vertices’ four-bit tip contacts. Its upper ten bits give private edges in lexicographic order. The checker reconstructs these labeled graphs. The tips $3,4$ already share eleven forced neighbors, as do $5,6$. With maximum degree at most eleven there is no room for any extra neighbor of a tip. The respective twin types are $001$ and $000$.

Type $001$ has 496,155 admissible cross-edge encodings. The single-apex rule covers 358,711 and the double-matching rule covers the other 137,444. Type $000$ has 1,070,650 admissible encodings, with 859,799 covered by the single-apex rule and 210,815 more by the double-matching rule. Its final orbit of 36 has a literal. The earlier single-tip investigation stopped after finding a survivor for each type. Its first survivors in these two types both normalize to cross-edge code 180917 and both pass the double-matching rule.

## Reproduction and status

Run from this directory with Python 3.10 or later and a C++20 compiler.

```sh
python3 -B check.py
```

For only the two types from the original wing triple, run `python3 -B check.py --target-only`. The default command rebuilds the census, compares all twenty types to their expected orbit and encoding counts, checks the five literal witnesses against the original graphs, and verifies that their keys are exactly the residual orbit representatives. The figures in each column of `expected.tsv` are orbit count / encoding count. The six columns after the type are all completions, the comparison single-tip domain, twin-admissible completions, one-apex reductions, further double-matching reductions and the literal residual.

An independent reviewer regenerated the full domain and constructed a packing and cover in every retained orbit. The general conjecture and the full degree-eleven, book-five case remain open. [Independent review](review/README.md) · [Census source](enumerate.cpp) · [Verifier](check.py) · [Exact counts](expected.tsv) · [Five literals](literals.jsonl) · [Replay output](replay.txt)

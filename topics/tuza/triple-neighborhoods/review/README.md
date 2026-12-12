# Independent review of the common-neighbor triangle boundary bounds

**Verdict.** Let $G$ be a finite simple edge-minimal counterexample to Tuza’s inequality with book number at most five. For three distinct vertices $B$, let $H=G[\bigcap_{b\in B}N_G(b)]$. Let $F$ be a nonempty set of triangles of $H$ containing no complete four-face tetrahedral boundary, let $v$ count vertices in those triangles, and let $\ell$ count edges belonging to exactly one triangle of $F$. The six local certificates and the deductions $3\ell\geq 2v$ and $11\ell\geq6|F|$ pass independent review. The result requires no maximum-degree bound on $G$. This review was agent-assisted and non-blind. No Lean or Rocq verification is claimed. [Tuza’s original problem](https://doi.org/10.1007/BF01787705)

## The six local certificates

Each edge of $H$ has three common neighbors in $B$ and thus at most two in $H$. Consequently each vertex link in $H$ has maximum degree at most two. Also $\Delta(H)\leq5$, since every neighbor of $x$ in $H$ makes a triangle with $xb$ for any $b\in B$. These deductions hold even if $B$ contains an edge.

On a square in a vertex link, at least three doubled rim edges give a three-edge path of designated second pages. After reversal and renaming, their equality patterns are $aaa,aab,aba,abc$. The $aba$ case gives six pages on the middle edge. For the other three I reconstructed the packing, selection, and marked edges in the forced subgraph, allowing all unprescribed adjacencies. These are the three square certificates.

On a path with five rim vertices, internal path vertices already have their two permitted link neighbors. The only possible extra edge within the path is its endpoint edge. Its presence closes a five-cycle. Either rim graph is triangle-free, so any second page of a path edge is outside the five rim vertices and differs from the hub. If all four edges have second pages, either two adjacent pages differ or all four agree. An adjacent unequal pair occurs at an end or in the middle, up to path reversal. Four equal pages contain three consecutive equal pages at an end. The three path certificates handle these cases. In particular a five-cycle has at least two singly covered rim edges, since any four chosen edges of a five-cycle are consecutive. A five-vertex path has at least one singly covered rim edge.

| Pattern | Packed triangles | Selected edges | Marks with five verified pages each |
|---|---:|---:|---:|
| Square, $aaa$ | 8 | 16 | 8 |
| Square, $aab$ | 7 | 14 | 8 |
| Square, $abc$ | 9 | 18 | 10 |
| Path, adjacent unequal pages at an end | 9 | 18 | 9 |
| Path, adjacent unequal pages in the middle | 8 | 16 | 8 |
| Path, three consecutive equal pages | 7 | 14 | 9 |

For each certificate I checked all edges of the packing, edge-disjointness, and the selection budget. The marks are the packed edges outside the selection. Every mark already has five distinct common neighbors in the forced graph, and all five resulting triangles meet the selection. The ambient book bound excludes any additional triangle through that mark. Thus deleting marks and selected edges allows a packing in the remainder to extend by the certified packing and a transversal in the remainder to extend by the selection. This contradicts edge minimality for every completion of the forced graph. The degree-free conclusion is an exclusion in an edge-minimal counterexample. For example, the join of an independent triple and the icosahedral graph has book number five and a closed non-tetrahedral triangle component, so dropping minimality would change the statement.

## Boundary count

Use the union of the triangles of $F$ as a two-dimensional complex, including exactly their vertices and edges. Let $P$ be the vertices incident to a singly covered edge and $I$ the other vertices. Vertex links in this union are simple graphs of maximum degree two, have at most five vertices and have no isolated vertices. A vertex in $P$ has a path component in its link. The two endpoints of that path correspond to distinct singly covered edges incident to the vertex. Summing over $P$ gives $|P|\leq\ell$.

For $x\in I$ every link vertex has degree two. A simple cycle has at least three vertices, and the limit of five prevents two cycles in the link. Thus the link is a single cycle of length three, four or five. This count includes the possibility of singular vertices before the degree bound is applied. On a square or pentagon the preceding reductions give at least two singly covered rims. A rim having only the triangle through $x$ in $H$ certainly has only that triangle in $F$. On a three-cycle with vertices $a,b,c$, the tetrahedron $xabc$ exists in $H$ but $abc$ is absent from $F$. Both possible ambient $H$-pages of $ab$ are $x$ and $c$, so $ab$ has just one selected page in $F$. The same applies to the other two rims, giving three singly covered opposite edges at $x$.

Let $p$ be the number of vertices in $P$ incident with four selected triangles. A boundary vertex has at most four selected triangles. In fact the number of link edges equals its vertex count minus its number of path components. To attain four it must have five vertices and one path component. With no isolated vertices the only two types are $P_5$ and a disjoint $C_3$ and $K_2$. A $P_5$ contributes a singly covered opposite rim by the path reduction (also valid when its endpoints are adjacent in $H$). The three-cycle component contributes three as above. Every singly covered edge has precisely one opposite vertex in its unique selected face. Charging opposite edges therefore gives $\ell\geq2|I|+p$ with no double counting. In particular $3\ell\geq 2v+p$.

Summing triangle incidences over vertices gives $3|F|\leq5|I|+3|P|+p$. The two preceding charges yield

$$
6|F|\leq 10|I|+6|P|+2p\leq11\ell-3p\leq11\ell.
$$

A full tetrahedral boundary has $\ell=0$ and four faces, so its exclusion from this estimate is essential. The proof uses the four-face condition and allows a proper subset of tetrahedral faces.

## Closed components, collapse and the Euler inequality

In a closed component of triangles joined by common edges, each vertex link is a single cycle by the same two-regular link argument. A square or pentagon would have a singly covered rim. A three-cycle forces a tetrahedron. Its fourth face must occur in the component, since the rim already has just the two possible pages and both must be in the component. Every one of its six edges has its two pages inside that tetrahedron. No other face can be edge-adjacent to its four faces, so the entire component is this tetrahedral boundary. The argument permits vertices where distinct parts of a complex might otherwise meet only at a vertex.

Consider any graph subgraph $J$ of $H$, in particular any induced subgraph. Its clique complex has dimension at most three because every edge of a five-clique would have three common neighbors in $H$. Distinct tetrahedra cannot share a triangular facet. In fact they cannot share an edge, since one tetrahedron already supplies both possible pages of each edge. Collapse each tetrahedron with one of its free triangular facets. The remaining triangle set contains no full tetrahedral boundary. At every subsequent step a nonempty set of remaining triangles has a singly covered edge by the inequality just proved. It is a free edge, and collapsing it with its unique triangle preserves the property of having no full tetrahedral boundary. This produces a graph. Alternatively, a closed residual component would also be a whole original triangle component, since both pages of each of its edges were retained. The fourth facet of every original tetrahedron has already been removed. These arguments apply to the clique complex of a graph subgraph. A simplicial subcomplex that retains all four triangles of a tetrahedron but omits its three-simplex need not collapse to a graph.

Write $e_J,v_J,t_J,k_4(J),c_J$ for the edge, vertex, triangle, tetrahedron and connected-component counts of $J$. The first collapses remove $k_4(J)$ triangles and no edges. Each of the following $t_J-k_4(J)$ collapses removes one edge and one triangle. The vertices persist, and a deleted edge can be replaced by the other two edges of its triangle, so the component count also persists. The resulting graph has at least $v_J-c_J$ edges. Thus $t_J-k_4(J)\leq e_J-v_J+c_J$, including for empty or disconnected $J$.

## Reproducible checks

[The square checker](squares.py) transported all three certificates through all equality patterns and all path orientations with three and four specified pages. Among the 256 four-page placements, 148 receive a certificate and 108 already violate the book bound. [The path checker](paths.py) tested the three path certificates with every assignment of up to four page labels in both orders. For four specified pages, 172 of 256 placements receive a certificate and 84 already violate the book bound. The same counts hold after adjoining the endpoint edge. As a separate check the direct [pentagon replay](wheels.py) accepted the two pentagonal templates (10 packed and 20 selected, or 9 packed and 18 selected). The boundary proof above uses only the three square and three linear-path templates. [Recorded counts](recorded-run.json)

Run the following from this review directory, supplying the two certificate files from the associated topic package.

```sh
python3 -B verify.py ../three-rim-pages/certificates.json ../five-vertex-path/certificates.json
```

The [finite stress test](small_graphs.cpp) independently applied the degree, page and rim consequences to all $2^{21}$ labelled graphs on seven vertices. For the 1,293,453 graphs passing those filters it checked the collapses, component counts and Euler bound. It found 33,880 tetrahedra and tested both boundary inequalities on 11,944,824 nonempty triangle families containing no full tetrahedral boundary. It found no counterexample. This stress test supplements the all-orders proof. I used Python 3.13.5 and Apple Clang 21.0.0. [Recorded stress-test output](small-graph-counts.txt)

```sh
c++ -std=c++20 -O3 small_graphs.cpp -o /tmp/tuza-small-graphs
/tmp/tuza-small-graphs
```

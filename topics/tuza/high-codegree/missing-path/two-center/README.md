# House reductions at the two original centers

Every one of the 1,488 distinct IDs in [the certificate file](certificates.jsonl) has a packing–covering edge reduction in every ambient graph realizing its recorded pair of center neighborhoods with book number at most five. The [input](pairs.json) preserves the original 1,587 zero-based exploratory IDs. The [recorded output](recorded.json) gives the 99 IDs outside this certificate bundle. The derivation and exhaustiveness of the exploratory input remain outside this review. Formal verification is ⬜ None.

| Certificate family | Distinct IDs | Packed triangles, summed over certificates | Unhit core triangles | Book-five marks outside the center stars |
| --- | ---: | ---: | ---: | ---: |
| Full core with mixed rim triangles | 1,460 | 16,457 | 0 | 0 |
| Partial core | 4 | 40 | 4 | 0 |
| Reserved rim | 11 | 131 | 0 | 0 |
| Direct packing and cover | 13 | 154 | 0 | 15 |

The four rows have disjoint IDs. The final deficit is zero in every certificate.

## Representation

Vertices 0 and 1 are centers and vertices 2 through 6 are their five common neighbors. Among these tips the four missing edges are $23,34,45,56$. The private neighbors at centers 0 and 1 have positions 7 through 11 and 12 through 16, respectively. Every site is encoded by its ten-bit private graph in lexicographic pair order and then five five-bit parent sets in tip order. A position with no private edge and no tip contact is inactive. The input records the two sites up to private-position permutations at each center, common path reversal, and center exchange. The verifier checks canonicality under these actions and the original input digest.

A certificate row identifies its input pair by `id`. The arrays `mark`, `packing`, and `cover` list marked edges, packed vertex triples, and selected edges. The verifier constructs the graph from the pair, checks that all packed triangles exist and have pairwise disjoint edges, verifies the budget, checks that selected edges contain all spent unmarked edges, and enumerates the triangles on every mark. These conditions give a reduction by deleting the marked and selected edges. A packing in the remainder can be extended by the listed triangles, and a cover in the remainder can be extended by the selected edges.

## Ambient triangles and edge disjointness

The center edge already has five common neighbors. The private sites are therefore disjoint in every realization of book number at most five. A triangle containing a center edge is fixed by that center's own private graph, contacts and the core. Edges between the two private sites and edges to other exterior vertices cannot add a triangle on such a mark. An inactive private neighbor, if actually present, also contributes no triangle to the center link. For the 13 direct certificates, the verifier requires every noncenter mark to have five distinct common neighbors in the given graph. This exhausts its possible ambient triangles. All triangles on these saturated marks meet the selected edges.

For the mixed move, take an already selected, unspent rim edge $ab$ and a private parent $p$ of both tips. Pack $abp$ and select both $ap$ and $bp$. The marginal deficit is zero. Restoring the two contacts to the residual site only introduces triangles containing a selected contact. Edge-disjointness of the final packing checks the availability of each rim across both sites and the availability of each contact inside its site.

The four partial-core certificates leave one unhit core triangle apiece. The verifier checks that these unhit triangles contain no marked edge and no center–tip spoke packed at an exterior site. All 16 such packed spokes in those four certificates are marked. The eleven reserved-rim certificates cover every core triangle and pack fourteen mixed rim triangles in total.

## Reproduce

This independent agent-assisted replay uses Python 3.10 or later with its standard library. Run from this directory.

```sh
python3 -B verify.py
```

The checker reads the data beside it and prints the expected counts, remaining IDs, and the certificate digest. The exploratory C++ search and its price tables are unnecessary for replay.

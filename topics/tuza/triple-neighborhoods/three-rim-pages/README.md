# Three second pages around a four-cycle force a Tuza reduction

Let $G$ be a finite simple graph of book number at most five. Fix a triple $B$ of distinct vertices and let $H$ be the subgraph induced by their common neighbors. Suppose the link of some vertex $v$ in $H$ contains an induced four-cycle. If at least three of its edges each lie in a second triangle of $H$ besides the one through $v$, then $G$ admits a local packing and cover reduction. The statement places no maximum-degree condition on $G$.

Consequently, in an edge-minimal counterexample at most two of the four rim edges can have a second $H$-page. In the degree-eleven investigation, this also precludes a closed component in the triangle-adjacency graph of $H$ whenever $H$ is $K_4$-free, has at most eleven vertices and has maximum degree at most five. The [certificates](certificates.json) and [direct checker](verify.py) reproduce the argument below. The [independent review](../review/README.md) checked the positive certificates and their use in the boundary theorem. Lean or Rocq coverage is ⬜ None.

## Four equality patterns

Label the hub $0$ and the rim $1,2,3,4$ in cyclic order, with second pages on $23$, $34$ and $41$. The induced rim ensures each page vertex is outside the rim and the hub. All three belong to $H$, so every member of $B$ is adjacent to each of them, to the hub, and to the rim. Label the triple $9,10,11$ and label distinct page vertices $5,6,7$ in order of occurrence.

Up to renaming the pages and reversing the path $2,3,4,1$, their equality patterns are $aaa$, $aab$, $aba$ and $abc$. In pattern $aba$ the repeated page is adjacent to all four rim vertices. The common neighbors of $3,4$ therefore include the hub, both distinct pages and the triple $B$, contrary to the book bound.

For each other pattern, form the graph of forced edges. Include the four rim edges, the four hub spokes, the two rim incidences of each specified second page, and all edges from $B$ to these vertices. The certificate specifies a packing $P$ and selected edges $X$ in this graph.

| Page pattern | Packed triangles | Selected edges |
| --- | ---: | ---: |
| $aaa$ | 8 | 16 |
| $aab$ | 7 | 14 |
| $abc$ | 9 | 18 |

Let $M$ be the set of all edges used by $P$ outside $X$. The checker verifies that the packed triangles are edge-disjoint, that $|X|\leq 2|P|$, and that every edge of $M$ already has five distinct forced triangles, each meeting $X$. The book bound guarantees that the same statement holds in the ambient graph, regardless of any other adjacency. Delete $M\cup X$. A triangle packing of the smaller graph can be enlarged by $P$, and a transversal can be enlarged by $X$. This gives the claimed reduction. This application uses Gregory J. Puleo's edge-reduction framework, Definition 4.2 and Lemma 4.3. [Puleo, arXiv:1308.2211v3, pp. 9–10](https://arxiv.org/pdf/1308.2211v3#page=9)

## Closed components

Join two distinct triangles of $H$ when they share an edge. In a closed component, every edge of its triangle union belongs to exactly two component triangles. At each component vertex its link in that union is a disjoint union of cycles. The $K_4$-free hypothesis rules out a link cycle of length three, and the maximum degree bound of five allows only one cycle, of length four or five.

If all vertices in the union had degree five, writing $n$ for their number gives $5n/2$ edges and $5n/3$ triangles. Subtracting the edge count from the sum of the vertex and triangle counts gives the integer $n/6$. Since $0<n\leq11$, this forces $n=6$ and the union to be $K_6$, contrary to $K_4$-freeness. Thus the component has a vertex with four-cycle link. The same cycle is induced in its full $H$-link, since any chord would give a $K_4$. Every rim edge has its second component triangle, so the local reduction applies.

## Replay

```sh
python3 verify.py
```

The replay uses only the Python standard library. It constructs the four equality patterns and their forced graphs from the definitions. No optimization software is needed for verification.

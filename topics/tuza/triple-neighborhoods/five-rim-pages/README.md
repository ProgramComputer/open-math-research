# Second pages on a pentagonal rim and collapse of the triangle complex

Let $G$ be an edge-minimal counterexample to Tuza's inequality with book number at most five. Let $H$ be the graph induced by the common neighbors of any three distinct vertices $B$. In the link in $H$ of any vertex $v$, a five-cycle has at least two rim edges whose only $H$-triangle is the one through $v$. The local reduction does not require a bound on the order of $H$ or the maximum degree of $G$.

Two [explicit certificates](certificates.json) suffice. The [direct checker](verify.py) uses Python's standard library. The [independent review](../review/README.md) checked the pentagonal reductions. Lean or Rocq coverage is ⬜ None.

## The two pentagonal reductions

For every edge of $H$, its three pages in $B$ leave room for at most two $H$-pages. Consequently every vertex of every $H$-link has degree at most two. In particular a five-cycle in such a link has no chord.

Label the hub $0$, the cyclic rim $1,2,3,4,5$, and the triple $20,21,22$. A second page of a rim edge means an $H$-triangle on that edge with a page vertex different from the hub. That vertex is outside the rim since the cycle has no chord. Construct the graph consisting of the hub spokes, the five rim edges, the two incidences of each designated page, and all edges from $B$ to these vertices.

| Configuration | Designated second pages | Packing | Selected edges |
| --- | --- | ---: | ---: |
| Adjacent edges with distinct pages | $45$ has page $6$ and $51$ has page $7$ | 10 | 20 |
| Three consecutive edges with the same page | $34,45,51$ all have page $6$ | 9 | 18 |

In each graph let $P$ be the listed edge-disjoint triangles, $X$ the listed selected edges, and $M$ the packed edges outside $X$. Every edge of $M$ already lies in five distinct triangles, each hit by $X$. Therefore every ambient triangle meeting $M$ is hit by $X$. Removing $M\cup X$ frees $P$ for extending a packing and extends a transversal by $X$, with $|X|\leq2|P|$. This contradicts edge-minimality. The underlying reduction criterion is Puleo's Definition 4.2 and Lemma 4.3. [Puleo, arXiv:1308.2211v3, pp. 9–10](https://arxiv.org/pdf/1308.2211v3#page=9)

If three consecutive rim edges have second pages, those pages are either constant or there is an adjacent pair with distinct pages. Each possibility reduces. Four edges of a five-cycle always contain three consecutive edges. Thus at most three of the five rim edges have a second page.

## Consequences together with the four-cycle reduction

Assume the [four-cycle reduction](../three-rim-pages/README.md). Let $T$ be any nonempty subset of the triangles of $H$, with its edges and vertices. An edge is a boundary edge of $T$ when it belongs to exactly one triangle in $T$. At a vertex whose link in $T$ contains a cycle of length four or five, at least two of its rim edges are boundary edges. Indeed the cycle remains induced in the full $H$-link, because every full link has maximum degree two. An edge with two $T$-pages also has two $H$-pages, and the corresponding rim result bounds how many of these are possible. A boundary edge has only one opposite triangle vertex in $T$. It follows that the number of boundary edges of $T$ is at least twice the number of vertices whose link contains such a cycle.

Suppose no edge is a boundary edge. Each link in the triangle union is a disjoint union of cycles. It has at most five vertices, since every $H$-neighbor of $v$ is a common neighbor of $v$ and each fixed member of $B$. Four- and five-cycles are excluded. If a three-cycle $abc$ occurs at $v$, the four vertices span a $K_4$ in $H$. The face $abc$ must belong to $T$, since $ab$ already has its two possible $H$-pages at $v$ and $c$. Every edge of this tetrahedron has its two faces within the tetrahedron. Its four faces therefore form an entire component under adjacency of triangles along edges.

In particular, if $H$ is $K_4$-free, every nonempty remaining set of triangles has a boundary edge. Removing a triangle together with such an edge gives an elementary collapse. Repeating until there are no triangles collapses the triangle complex to a graph. The tetrahedron component is the explicit exception when $H$ is allowed to contain $K_4$.

## Replay

```sh
python3 verify.py
```

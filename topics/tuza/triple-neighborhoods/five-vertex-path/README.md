# A five-vertex link path must have a singly covered rim edge

Let $G$ be an edge-minimal counterexample of book number at most five, and let $H$ be the common-neighbor graph of three vertices $B$. Let $r_1r_2r_3r_4r_5$ be a path in the $H$-link of a vertex $v$. Each rim edge belongs to the triangle through $v$. Among any three consecutive rim edges, at least one has just that single $H$-triangle. In particular, this holds of at least one edge of the full four-edge path.

The proof uses three [packing and cover certificates](certificates.json). The [checker](verify.py) also tests the limit of the method in the unique remaining three-second-page arrangement. No maximum-degree bound on the ambient graph is required. The [independent review](../review/README.md) checked the positive certificates and their use in the boundary theorem. Lean or Rocq coverage is ⬜ None.

## Proof

Each edge of $H$ has room for at most two $H$-pages because it also has the three pages in $B$. Thus all $H$-links have maximum degree two. Each vertex of $H$ has at most five $H$-neighbors, by applying the book bound to a spoke from that vertex to a member of $B$. The five labeled path vertices exhaust the $H$-neighbors of $v$. The only further edge possible among them joins the two path endpoints. With or without that edge, the graph induced by these five vertices is triangle-free. Consequently any second page on a rim edge is outside the path and differs from the hub.

Label the hub $0$, the path $1,2,3,4,5$, the three common neighbors $20,21,22$ and the designated exterior pages $6,7$. Use only the four path edges, five hub spokes, the incidences of the designated exterior pages with their rim edges, and the edges of the triple to the other vertices.

| Configuration | Designated page vertices | Packed triangles | Selected edges |
| --- | --- | ---: | ---: |
| Distinct pages on two adjacent rim edges at the path end | $45$ has $7$, $34$ has $6$ | 9 | 18 |
| Distinct pages on two adjacent rim edges in the middle | $23$ has $6$, $34$ has $7$ | 8 | 16 |
| Constant page on three consecutive rim edges | $23,34,45$ all have $6$ | 7 | 14 |

Path reversal supplies the reflected end cases. Three consecutive second pages are either all equal or include two consecutive distinct pages. In each applicable row the checker reconstructs the prescribed graph, verifies the packing, and checks that every packed edge outside the selected set lies in five forced triangles, all hit by the selected set. The ambient book bound ensures every triangle touching such a marked edge is hit. Removing the marked and selected edges frees the packing and extends a triangle transversal at cost at most twice the number of packed triangles. This is the reduction of Puleo's Definition 4.2 and Lemma 4.3. [Puleo, arXiv:1308.2211v3, pp. 9–10](https://arxiv.org/pdf/1308.2211v3#page=9)

## An exact obstruction with one gap

If three rim edges have second pages without forming a consecutive run, up to reversal their positions are $12$, $34$ and $45$. Distinct pages on $34$ and $45$ reduce by the first certificate. If all three pages are the same, that vertex also neighbors both ends of $23$. All four rim edges then have a second page. The only arrangement left has a page $a$ on $12$ and a different page $b$ on both $34,45$.

Take the forced graph for exactly that arrangement, with no other edges. It has 11 vertices, 38 edges and 49 triangles, with ten edges in five triangles. In this graph there is no nonempty packing $P$ and set $X$ with $|X|\leq2|P|$ such that every packed edge outside $X$ lies in five triangles and all triangles touching each such edge meet $X$. The graph itself has a 14-edge transversal and an eight-triangle packing, both checked explicitly. The failure concerns the stated rule for marking edges.

The exact check enumerates every nonempty packing. Every packed edge contained in fewer than five triangles must be selected. Once these mandatory edges have been selected, every still-unhit triangle sharing a packed edge must be covered within the remaining budget. The checker picks one such triangle and branches on each of its three edges, recursively testing the remaining uncovered triangles. This exhausts all permissible selected sets. The count was 1,111,518 nonempty packings, with maximum size 11 and zero successful covers.

```sh
python3 verify.py
```

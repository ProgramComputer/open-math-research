# A six-clique with one missing exterior page

Let $K$ be a six-clique in a finite simple graph $G$. Assume the six vertices of $K$ have degree at most eleven. Exactly one edge $uv$ of $K$ has no common neighbor outside $K$. Each of the other fourteen edges $ij$ has a unique exterior common neighbor $p_{ij}$, and these fourteen vertices are distinct. Assume each spoke $ip_{ij}$ belongs to at most five triangles. Then $G$ admits a nonempty packing–transversal reduction for Tuza’s conjecture.

In particular an edge-minimal counterexample with maximum degree at most eleven and book number at most five cannot contain this configuration, even when all six clique vertices have degree eleven and their private neighbors are mutually nonadjacent. This strengthens the earlier [degree-dependent sufficient condition](../six-clique-pages/README.md#missing-pages-and-lower-degree-centers). The conclusion concerns a local reduction. The general book-five inequality remains open in the sources searched. **Formal verification is ⬜ None.** [Tuza’s statement](https://doi.org/10.1007/BF01787705) · [Puleo’s reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006) · [Kandasamy’s earlier local constructions](https://arxiv.org/html/2610.15269v1#S4)

## Geometry of the six neighborhoods

Label $u,v$ by 0,1 and the remaining centers by 2 through 5. Write $D_i$ for the graph induced by the neighbors of center $i$ outside $K$. It has at most six vertices. A vertex adjacent to at least three centers would be the exterior common neighbor for multiple clique edges, contrary to the hypotheses. Consequently the sets $V(D_i)$ and $V(D_j)$ have at most one vertex in common and their edge sets are disjoint. At center 0 or 1 there are four labelled pages and at most two private vertices. At every other center there are five labelled pages and at most one private vertex. An isolated dummy private position may be added to encode a smaller graph. Any selected dummy spoke may be omitted in the actual graph and no packing uses such a spoke.

A center spoke in zero triangles can be deleted. For a spoke in just one triangle, mark that spoke, pack its triangle and select the other two edges. Hence we may assume each center spoke lies in at least two triangles. The triangle count on $ip_{ij}$ is one plus the degree of $p_{ij}$ in $D_i$. This degree is therefore from one to four. At an ordinary center $i$ in $\{2,3,4,5\}$, a real private vertex has degree at least two in $D_i$, since its spoke has no other center as a common neighbor.

## First try a single ordinary center

At an ordinary center the entire link consists of a five-clique, its matching to the five page positions, and the edges of $D_i$. For any edge-disjoint triangle packing $A$ inside this link, choose a matching $M$ in the remaining edges and a vertex set $Q$ covering the edges left outside $A$ and $M$. Pack $A$ and the triangles joining the center to $M$. Mark every spoke of the center. Select the edges of $A$, the matching edges and the spokes to $Q$. The effective cost, meaning selected edges minus twice the number of packed triangles, is $|A|-|M|+|Q|$. A nonpositive cost gives the required reduction.

Enumerating the exterior graphs up to permutations of the five pages gives 305 types. The single-center test removes 135 with $A$ empty and 48 with $A$ nonempty. The 122 remaining types give the upper bounds used below. Both enumerations start from the $2^{15}$ labelled six-position masks. At the two endpoints we keep every exterior graph satisfying the upper bound of four on its four page degrees. There are 996 types up to permutations of the four pages and the two private vertices. Keeping isolated or degree-one page vertices here enlarges the endpoint domain. [Independent ordinary-site review and positive certificates](review-ordinary/README.md)

## Combining a clique packing with the six sites

A template packs some of the fourteen page triangles and some triangles in $K$. All the clique edges they spend must be distinct. Partition $K$ into two triples and select the six edges within the triples. For each crossing edge with a page, require at least one of its two page spokes to be selected. This covers every triangle with two or three centers, including a page triangle omitted from the packing.

At $i$ let $F_i$ be the set of pages whose spoke is still free for packing and $B_i$ the set whose spoke the template requires in the cover. On $D_i$, choose an edge-disjoint packing $A$, a matching $M$ outside $E(A)$, and a vertex set $Q$. The page ends used by $M$ must lie in $F_i$. The set $Q$ must contain $B_i$ and meet every edge outside $E(A)\cup M$. Pack $A$ and the triangles formed by joining the center to the edges of $M$. Select $E(A)$, $M$, and the spokes to $Q$. The minimum possible contribution is

$$
p_i(F_i,B_i)=\min\bigl(|A|+|Q|-|M|\bigr).
$$

Side packings share no exterior edge between centers. At each page, the free-spoke restriction prevents reuse of an edge from the initial packing. A triangle with just one center is covered by its local selection. Every packed edge outside the six marked center stars is also selected. Therefore the full reduction works whenever

$$
6-2\bigl(\text{packed page triangles}+\text{packed clique triangles}\bigr)
+\sum_{i=0}^{5} p_i(F_i,B_i)\le 0.
$$

This covers every marked triangle in the ambient graph. Any edge invisible to the six links creates no new triangle through a center.

## Six explicit templates suffice

For an ordinary center replace $p_i$ by its maximum over the 122 possible sites and every labelling. By permutation symmetry this upper bound depends only on $|F_i|$, $|B_i|$, and $|F_i\cap B_i|$. In each row below the constant includes the initial selection and packing and the four ordinary-site bounds. A row works if its constant plus the two actual endpoint costs is nonpositive. The [template data](templates.json) specify the page triangles, the partition and every required spoke. The latter may be required even at an end whose spoke was already spent in the packing.

| Template | Packed pages | Packed clique triangles | Constant |
|---|---:|---|---:|
| 1 | 14 | none | $-6$ |
| 2 | 2 | 012, 035, 134, 245 | $-1$ |
| 3 | 12 | 014 | $-5$ |
| 4 | 8 | 023, 145 | $-2$ |
| 5 | 8 | 023, 124 | $-2$ |
| 6 | 11 | 023 | $-4$ |

Permuting the four ordinary centers and exchanging 0 and 1 gives 71 distinct pairs of endpoint states. Fix any identification of the first endpoint with its catalogue representative. The second endpoint can have any of the 996 types and any of 24 identifications of the ordinary centers. Every one of the $996^2\cdot24=23{,}808{,}384$ ordered choices passes at least one state pair. This proves the desired reduction. The check only requires that all actual realizations occur in this domain.

## Verification

Run from the repository root with Python 3.10 or later and a C++20 compiler.

```sh
python3 topics/tuza/high-codegree/one-missing-page/verify.py
```

The [driver](verify.py) generates both domains, rebuilds the [site costs](site-profiles.cpp), validates every template and checks all endpoint identifications. In the final step bit $b$ represents the second endpoint having type $b$. For each fixed first endpoint and identification it takes a union over the 71 valid state pairs and requires that every bit is present. The checker uses exact integer arithmetic, the standard library and the [earlier matching routines](../../book-four-eleven/incidence/link.hpp). It uses no graph generator or optimization solver. Separate non-blind agent-assisted reviews accepted the singleton reductions and the six-center transfer. The 122 retained exterior masks, rooted graph encodings and link orders agree exactly between those two reviews. The independent transfer checker reconstructed 379,904 site costs and tested 11,916,144 endpoint identifications when each pair of endpoint types is counted once. [Run record](results.json) · [Ordinary-site review](review-ordinary/README.md) · [Transfer review](review-transfer/README.md)

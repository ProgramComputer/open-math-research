# An unmatched vertex receives at most four units

Let $G$ be an edge-minimal counterexample to Tuza’s inequality with maximum degree eleven and book number at most five. Use the preceding results that every edge lies in at most six four-cliques, the edges in six four-cliques form a matching $T$, their endpoints have degree eleven and their five common neighbors induce $K_{2,3}$. Use the [92 permitted signatures](../review/signatures.json) of a marked edge viewed from one of its pages and the [specified integer weights](../review/exact.json). The denominator is 36. At any vertex $v$ outside the matching, the sum of the weights of the edges in $T$ with both endpoints in $N(v)$ is at most **144**, or four units. This statement concerns those fixed weights. The bound on the *number* of visible edges remains five.

## Local graph and possible overweights

The graph $L=G[N(v)]$ is induced and has at most eleven vertices. Each vertex of $L$ has degree two through five. Indeed, an edge in no triangles can be deleted, and an edge in a unique triangle reduces by deleting that triangle, packing it and selecting its other two edges. Each vertex of $L$ lies in at most five link triangles, since $v$ is unmatched. At most five disjoint edges fit, and each weighs at most 36. A sum above 144 thus needs exactly five positive-weight edges and order ten or eleven.

The [graph filter](filter.cpp) takes all simple graphs of either order and the required degree bounds from nauty geng, including disconnected graphs. If $xy$ is marked, the common neighbors of $x,y$ in $L$ are exactly the two or three vertices in the part of $K_{2,3}$ opposite $v$. They are independent. The filter requires a five-edge matching meeting this test.

The filter also discards links with a one-center reduction. For a link matching $M$, pack the triangles $vxy$ for its edges. A certificate selects the rims $M$ and the spokes at a vertex cover of $L-M$. For the budget to work it suffices that a vertex set $S$ has complement of size at most $|M|$ and every edge of $L[S]$ lies in $M$. The test scans all $S$ of size at least $\lceil|L|/2\rceil$, requires that $L[S]$ be a matching, and asks if that matching extends to the requisite size. All triangles destroyed by deleting the spokes at $v$ and the selected rims meet the selection. The packed triangles extend a packing of the remainder.

The portable verifier retains all possible markings whose weight sum exceeds 144. It keeps the shared neighbors identified in a fixed order on both sides of each marked edge. The parents on each side are the other neighbors of that endpoint in $L$. Their induced edges and incidence to the common neighbors determine the site's contribution to the rooted signature. Relabelling the common vertices, the parents on each side, and the two endpoints themselves preserves it. The verifier enumerates every matching of size five, discarding a branch only when free vertices or the possible remaining weight cannot suffice. Smaller matchings are bounded without computation.

## Simultaneous exterior pages

For each marked edge $e_i=x_i y_i$, write $C_i=N_L(x_i)\cap N_L(y_i)$ and $k_i=|C_i|$. Exactly $4-k_i$ of its five common neighbors are outside $N[v]$. Each such vertex must meet both endpoints and every vertex of $C_i$, since it belongs to the same part of the $K_{2,3}$ as $v$. Exterior pages of different marked edges may coincide.

A block is the nonempty set $I$ of marked edges served by a single exterior vertex. Its forced old neighbors are the union of $\{x_i,y_i\}\cup C_i$ over $i\in I$. A marked edge with both endpoints in this union must belong to $I$. The algorithm considers *all* multisets of blocks in which index $i$ occurs exactly $4-k_i$ times. Blocks may be repeated, representing distinct exterior vertices. For a given marking, the forced graph has vertex set $N[v]$ plus one vertex per block and only the forced incidences. Extra adjacencies in $G$ can only increase degrees and the counts of triangles or four-cliques on edges.

The tests reject a block with more than eleven old neighbors or an exterior-to-old edge already in more than five triangles or more than six four-cliques. For old vertices they keep the remaining degree and, for old–old edges, the remaining books and four-cliques. Every unmarked old–old edge has at least one matched endpoint because at most one old vertex is outside the five pairs. It can belong to at most five four-cliques. A block with forced old-neighbor set $S$ adds an old neighbor incidence at each vertex of $S$, one book page at each edge $ab$ inside $S$, and exactly $|S\cap N_L(a)\cap N_L(b)|$ additional four-cliques through that edge in the forced graph. These integer debits add over the blocks; possible further cliques in the ambient graph only strengthen the tests.

Of 710 overweight link/marking choices, five multiset partitions survive. They lie on three marked graphs. Two partitions weigh 180, and three partitions on the remaining graph weigh 148. The [surviving partitions](over-four.json) and [literal reductions](near-reductions.json) use labels 0 through $n-1$ for the old neighbors, $n$ for $v$ and $n+1,n+2,\ldots$ for successive blocks.

## Literal reductions under arbitrary completion

Three partitions force an exterior vertex adjacent to all of $N(v)$. At order eleven the degree bound makes that its full neighborhood. At order ten the link is 5-regular, so each spoke of the exterior vertex to an old neighbor is already in five triangles. A possible eleventh neighbor could not meet any old neighbor and its spoke would be in no triangle. Thus the full neighborhood is known in this case as well. For both large centers all edges among the old neighbors are known from the original induced link. The three literal certificates each pack ten triangles and select twenty edges.

In each of the other two partitions, use $v$ and two distinct exterior vertices each already adjacent to nine known old neighbors. The certificates pack thirteen triangles and select twenty-two old edges. For each of the two exterior centers select *every* additional incident edge beyond its nine specified spokes. There are at most four such edges in total. Every additional centered triangle hits a newly selected edge because all edges among the known old neighbors were already checked. The combined selection has at most twenty-six edges.

In each case delete the selected edges and all edges incident to the chosen centers. Every packed edge belongs to the selection or touches a center, so a packing of the remainder extends by the given triangles. A transversal extends by the selection because every destroyed centered triangle was covered and every other destroyed triangle used a selected edge. The remaining graph is a proper edge subgraph. This contradicts edge-minimality.

## Replay

```sh
python3 -B verify.py --geng /path/to/geng --cxx c++
```

The script uses the Python standard library and a C++20 compiler. The recorded run uses geng from the [repository's nauty pin](https://github.com/lonnen/nauty/tree/30199e042566a365834ae8979cd71ea1d74f0e2d), built with `./configure --enable-tls` and `make -j2 geng`. It generates all bounded graphs with `geng -q -d2 -D5 n`. The comparison of final marked graphs, exterior neighbor sets and certificates is invariant under relabelling. [Replay log](replay.log)

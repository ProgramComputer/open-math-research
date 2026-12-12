# Independent audit of the weight bound at an unmatched observer

Let $G$ be an edge-minimal counterexample to Tuza’s inequality under maximum degree eleven and book number five, and let $T$ consist of the edges in six four-cliques. Use the preceding page-incidence theorem’s integer weights from zero to 36 on the 92 visible signatures. If $p$ is outside the endpoints of $T$, then the total weight of tight-edge pages observed at $p$ is at most 144. The numerical bound permits four incidence paths to end at the same unmatched observer and yields $9|T|\le4|V(G)|$.

This is an independent, non-blind, agent-assisted review. It uses the earlier matching theorem, the $K_{2,3}$ characterization and the 92-signature support result. The replay starts with raw graph6 link generation. It uses independent implementations of the search for five observed matching edges, the single-center reductions, all identifications of required exterior vertices, and the literal certificate checks. There is no Lean or Rocq verification.

## Domain of the search

The link $L=G[N(p)]$ is exact. Its order is at most eleven and every degree is from two to five. An ambient edge in zero triangles is deletable. On an edge in one triangle, pack that triangle and select its other two edges. This proves the lower bound by edge-minimality. Each vertex in $L$ occurs in at most five link triangles because $p$ has no tight spoke and no edge exceeds six four-cliques.

Every tight edge observed at $p$ is an edge in a matching of $L$. If there are four or fewer, their total weight is at most $4\cdot36$. This includes every link of order below ten. Therefore a violation requires five disjoint marked edges in a link of order ten or eleven. No connectivity assumption is needed. The [census checker](census.cpp) receives all graphs of those two orders with the degree bounds from nauty’s geng, including disconnected graphs.

For each candidate edge $ab$, the checker constructs its two partial endpoint neighborhoods in the cone on $L$ at observer $p$. Its local common set has size two or three, is independent, and has the same allowed signature as the occurrence at a tight edge’s two endpoints in the predecessor calculation. Each ${a,b}$ has a unique weight. The checker enumerates every size-five matching with supported signatures, including all choices of an unmatched link vertex at order eleven.

For heavy markings it performs a separate center reduction search. For each nonempty matching $M$ of $L$, it deletes its rim edges provisionally and tests whether $L-M$ has an independent set $I$ of size at least $|V(L)|-|M|$. Pack one triangle $pab$ for every $ab\in M$. Select $M$ and the spokes from $p$ to $V(L)\setminus I$. Every triangle at $p$ is hit, all other spent edges are spokes at the specified center, and the cost is at most $2|M|$. The order of these tests differs from the producer’s enumeration.

| Link order | Raw graphs | Ordinary links | Five eligible edges allowing a matching | Supported five-edge markings before reductions | Markings above 144 | Removed by the center reduction | Remaining heavy markings |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 754,464 | 701,099 | 580 | 589 | 107 | 0 | 107 |
| 11 | 14,667,433 | 14,023,977 | 30,678 | 39,224 | 631 | 28 | 603 |

The “eligible” column counts graphs with a matching of five edges each having two or three independent common neighbors in the observer link. The next column counts matchings with their exact signatures in the known support, prior to single-center reductions.

## All identifications of exterior pages

Fix a heavy marking $a_i b_i$ for $1\le i\le5$. Its common graph in $G$ is $K_{2,3}$. The known pages in the observer’s closed neighborhood are $p$ and the $k_i$ common neighbors of $a_i,b_i$ in $L$. Consequently $4-k_i$ more pages, either one or two, are needed. None can equal $p$ or any link vertex. Its common-neighbor relationship with two link vertices would already be present in the exact induced link. The additional pages of a single marked edge are all distinct. An additional page can coincide with a required additional page of any other marked edge.

In the $K_{2,3}$ rim the $k_i$ visible common neighbors of $a_i,b_i$ form the part opposite $p$. An additional page lies in the same part as $p$ and must therefore be adjacent to all $k_i$ visible common neighbors, as well as to $a_i,b_i$. For each class of coincident additional pages we take the union of these forced old neighbors. Only forced edges are put into this graph.

The [gluing checker](glue.cpp) processes the five marked edges in order. For a single new slot it tries each currently known exterior vertex and one fresh vertex. For two slots it tries every pair of distinct existing vertices, every pair consisting of one existing and one fresh vertex, and two distinct fresh vertices. It sorts the resulting multiset of exterior incidence classes to quotient relabelings of fresh vertices. This construction includes all ways of identifying a slot with an already introduced exterior vertex. All other ambient vertices, further neighbors of these exterior vertices and any unforced exterior edges remain free.

At each stage the checker recomputes degree, book and four-clique counts on the whole forced graph. It rejects a degree over eleven, an edge having more than five pages or an edge in more than six four-cliques. It also rejects an unmarked edge already in six four-cliques that meets an endpoint of a designated tight edge, by the matching theorem. These are lower counts on forced edges, so adding ambient edges cannot invalidate any rejection. After all slots have been assigned, each of the five marked edges has all five pages. A coincident outside vertex forced adjacent to both ends of some further mark must already count toward those five, or the book test rejects the construction.

Only five partitions survive on three marked link graphs. Two have weight 180 and three have weight 148. The reviewer compared the exact graph6 label, five marked endpoint pairs, and multiset of forced outside neighborhoods in every surviving partition with the five supplied literal records.

## The five ambient reductions

The [literal records](five.json) use the complete old observer link and one or two additional centers. At an exterior center $c$, its forced neighbors are old link vertices, so adjacency between any two of them is fully specified by $L$. To cover every further triangle on a marked $c$-spoke, select all extra $c$-spokes beyond its recorded old neighborhood. The extra cost is at most $11-d_{\mathrm{known}}(c)$. This also covers a new adjacency to a different old link vertex or to another exterior center. There is no assumption on adjacency or nonadjacency between uninspected exterior vertices.

| Weight | Observer order | Packed triangles | Selected forced edges | Available extra spokes |
| ---: | ---: | ---: | ---: | ---: |
| 180 | 11 | 10 | 20 | 0 |
| 180 | 10 | 10 | 20 | 0 |
| 148 | 11 | 13 | 22 | 4 |
| 148 | 11 | 10 | 20 | 0 |
| 148 | 11 | 13 | 22 | 4 |

In the two cases with reserve four there are two exterior centers with nine forced neighbors each. In the order-ten case the additional center $c$ already has all ten old link vertices as neighbors, and each old vertex has five neighbors in $L$. Thus every known $cu$ spoke has five known pages. If $c$ had an eleventh neighbor $z$, it could not be adjacent to any old $u$ without creating a sixth page on $cu$. The edge $cz$ would then lie in no triangle, contradicting edge-minimality. The two centers are nonadjacent and have identical open neighborhoods. The other zero-reserve exterior centers all have eleven forced neighbors.

For every remaining case the [replay](replay.py) checks existence and edge-disjointness of all packed triangles, every selected edge, the coverage of all known triangles on each spent unselected spoke, and the total budget including additional spokes. Deleting the packed edges and the selected edges permits the packing and cover of a smaller graph to be extended, contradicting edge-minimality.

## Flow consequence

Keep a vertex for each tight edge and for each unmatched observer. Orient each page incidence from its tight edge to the observing unmatched vertex or to the tight edge containing the observer. Add unit-capacity incidence arcs, a unit-capacity supersource arc to each tight edge, and a capacity-four arc from each unmatched vertex to the sink. For a cut with tight-edge set $S$ and unmatched-vertex set $W$ on the source side, the previous internal-cancellation argument gives outgoing weight at least $36|S|$ from $S$. At most $144|W|$ can reach $W$. Since every incidence weight is at most 36, at least $|S|-4|W|$ incidence arcs cross the rest of the cut. The supersource and terminal arcs add $|T\setminus S|+4|W|$ to its capacity, giving total capacity at least $|T|$. Integral flow gives one incidence-disjoint path from every tight edge with at most four paths ending at each unmatched vertex. Consequently $|T|\le4(|V(G)|-2|T|)$.

## Reproduction

Use Python 3.10 or later, a C++20 compiler and nauty geng. The audit ran with the previously recorded nauty 2.6 build, base version identifier 26040. The SHA-256 of its geng.c was `0713ad87d9088681d27b76cd2aa09ba5ffd341c7efe3cba106db1b06371db92e`. Exact graph6 labels use that generator’s ordering. From this folder run

```sh
python3 -B replay.py /path/to/geng
```

The [recorded run](full-run.txt) starts with raw generation at orders ten and eleven. It checks the included [integer potential](../../review/exact.json) and [signature ordering](../../review/signatures.json) as inputs from the preceding page-incidence theorem.

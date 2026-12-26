# One below equality under successive bipartite links

Structural result for [Tuza's triangle packing and covering problem](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No formal verification or priority claim.

## 1. Statement and scope

For a finite simple graph write $\nu$ for the maximum number of edge-disjoint triangles and $\tau$ for the minimum number of edges meeting every triangle. The triangle support is the subgraph consisting of all edges in triangles and their endpoints. A graph is near-tight if $\tau=2\nu-1$.

Suppose the vertices can be ordered so that at each deletion the current vertex has a bipartite link, the graph induced by its remaining neighbors. This property is inherited by arbitrary subgraphs by restricting the order. It excludes four-cliques. It includes the odd-wheel-free class of [Aparna Lakshmanan, Bujtás and Tuza, Theorem 3, p. 384](https://doi.org/10.1007/s00373-011-1048-8), where every link is bipartite. Here only one bipartite link at a time is needed.

**Theorem 1.** A graph admitting such an order and containing a triangle has $\tau\le2\nu-1$. It is near-tight exactly in the following two cases.

* All its triangles share one edge.
* The triangle support is a wheel on a cycle of length five, consisting of that cycle and its five edges to one center.

In particular $\tau\le2\nu-2$ as soon as $\nu\ge3$.

The strict bound also follows from [Ruilin Shi's endpoint condition, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269) by excluding a first failure. We give a direct proof. The point at the near-tight threshold is that subtracting a maximum matching from the chosen bipartite link must leave another matching of the same size. The two corresponding remainders together account for every triangle avoiding the chosen vertex.

## 2. The first two packing numbers

In a four-clique-free graph, any family of triangles sharing edges pairwise has one common edge. Indeed two distinct triangles have a shared edge, and any third triangle meeting both in edges but avoiding that edge would complete a four-clique. Thus the result for $\nu=1$ follows.

**Lemma 2.** If a four-clique-free graph has $\nu=2$ and $\tau\ge3$, its triangle support is the wheel on a cycle of length five.

**Proof.** Take two edge-disjoint triangles. They cannot be vertex-disjoint. Otherwise every triangle meets exactly one of them in edges, since the two form a maximum packing and two edges in a triangle meet. Each resulting family must share edges pairwise, for otherwise we could append the other packed triangle to two disjoint members. This gives a cover of size two.

So the packed triangles share a vertex $c$. Every triangle contains $c$. Otherwise it must use the edge opposite $c$ in one packed triangle and at least one vertex of the other packed triangle, by the exclusion of a vertex-disjoint pair. Its three vertices all see $c$, giving a four-clique.

Thus the packing and covering numbers equal the matching and ordinary vertex cover numbers of the link at $c$. For the cover equivalence, any payment on a link edge can be replaced by a spoke to one endpoint. The link has matching number two and vertex cover number at least three. By König's theorem it contains an odd cycle. There are no triangles in the link, and a cycle of length at least seven would have three disjoint edges. Thus the cycle has length five. It has no chord since the link is triangle-free. Any additional edge off the cycle could be packed with two cycle edges avoiding its at most one endpoint on the cycle. This proves the lemma. $\square$

The five-cycle has matching number two and cover number three, so this wheel does attain the stated bound.

## 3. Subtracting two different matchings

**Proof of Theorem 1.** Work by induction on the number of vertices. We may first discard edges and vertices outside the triangle support. In view of the first two cases assume $h=\nu\ge3$ and suppose $\tau\ge2h-1$. Let $y$ be the first vertex of the order on the support, let $J$ be its bipartite link and put $m=\mu(J)$ for its matching number. We have $1\le m\le h$.

For any maximum matching $M$ of $J$ write $R_M=G-y-M$. Appending the triangles at $y$ gives $\nu(R_M)\le h-m$. A cover extends by paying the edges of $M$ and the spokes to a minimum vertex cover of $J$, at cost $2m$ by König's theorem.

If $m=h$, then $R_M$ has no triangle. Every triangle off $y$ uses exactly one edge of $M$, with its tip outside the neighborhood of $y$ by absence of four-cliques. Let $F\subseteq M$ be the set of edges used in this way. Choose one such triangle per member of $F$. Their edge sets are disjoint because the bases are disjoint and each tip lies outside the link. We may append the triangles at $y$ of a maximum matching of $J-F$. Conversely $F$ and the spokes to a minimum vertex cover of $J-F$ cover the graph. These bounds imply $\tau\le\nu$, impossible.

Thus $h-m>0$ and $\tau(R_M)\ge2(h-m)-1$. By induction $R_M$ is near-tight of packing number $h-m\in\lbrace1,2\rbrace$. All $2m$ payments in the cover extension are essential. In particular each member of $M$ is used by a triangle off $y$, since the minimum vertex cover of $J$ already covers all triangles at $y$ via spokes.

Using a minimum vertex cover of $J-M$ instead also suffices, since $M$ is paid. Therefore $J-M$ still has matching number $m$. Choose a second maximum matching $N$ there. The same reasoning applies to $R_N$ and the edges of $N$.

Every triangle off $y$ lies in $R_M$ or $R_N$. Otherwise it would use an edge of each matching, placing all three vertices in the triangle-free link $J$. Consequently

$$
2h-1\le\tau(G)\le m+\tau(R_M)+\tau(R_N).
$$

If $h-m=1$, the right side is $m+2<2h-1$ for $m=h-1\ge2$. Thus $h-m=2$. Both remainders have five-wheel support by Lemma 2.

Every member of $N$ lies on a triangle off $y$, and that triangle belongs to $R_M$. Thus $N$ is a matching of edges in the first wheel. Likewise $M$ is a matching in the second. A wheel whose center sees $y$ has at most two rim vertices seeing $y$, since those rim vertices must form an independent set. Hence a matching of wheel edges with all ends seeing $y$ has size at most one if it uses a spoke. Otherwise it has size at most two on the rim. In particular $m\le2$.

## 4. The two wheels cannot coexist

If $m=2$, both edges of $N$ are disjoint rim edges of the first wheel. Removing them leaves three faces, all in the second wheel. For $m=1$ the single edge of $N$ removes at most two faces, also leaving at least three. The intersection of any three different faces of a five-wheel is just the center, so both wheels have the same center $c$. The two rim cycles are distinct, since $N$ removes at least one face of the first wheel.

The rim cycles lie in the triangle-free link at $c$. They cannot share four edges, since a four-edge path has only one completion to a five-cycle. They therefore have exactly three shared edges.

If $m=2$ those three edges form a two-edge path and a disjoint edge, since two disjoint rim edges were removed. This uses all five vertices. The two ways of joining the ends of the path to the two ends of the edge would create a triangle in their union. Thus both completions cannot occur.

If $m=1$ both matching edges are spokes of the wheels, since only a spoke can remove two faces. The common rim edges form a path of length three, say $a,b,d,e$. Each rim completes it by a path of length two from $e$ to $a$. The spokes from $c$ to $a,b,e$ meet all wheel faces in both remainders. The matching number of $J$ is one, and $J$ contains two distinct edges at $c$, so every edge of $J$ contains $c$ by bipartiteness. Add $yc$ to the three spokes. This covers $G$ with four edges, contrary to $\tau(G)\ge2h-1=5$.

The contradictions prove the induction and Theorem 1. $\square$

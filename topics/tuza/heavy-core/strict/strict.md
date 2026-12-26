# A heavy core in a triangle component after deletion

26 December 2026 UTC. Reviewed partial theorems on [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). See the [independent agent-assisted review](review/README.md). No Lean or Rocq proof or priority claim.

## 1. Statements

Let $G$ be a finite simple graph. Write $\tau(G)$ for the minimum number of edges meeting every triangle and $\nu(G)$ for the maximum number of edge-disjoint triangles. The graph $H(G)$ on the same vertex set contains precisely the **heavy edges**, those in at least three triangles of $G$. All tests below recompute multiplicities in the indicated graph. A graph is seven-degenerate if every nonempty subgraph has a vertex of degree at most seven. Equivalently, it has no nonempty subgraph of minimum degree eight.

**Theorem 1.** If $G$ contains a triangle but no $K_4$, and $H(G)$ is seven-degenerate, then

$$
\tau(G)\le2\nu(G)-1.
$$

**Corollary 2.** For an arbitrary $G$, suppose that deleting one edge or the three edges of one triangle leaves a graph $Y$ without a $K_4$ for which $H(Y)$ is seven-degenerate. Then $\tau(G)\le2\nu(G)$.

If $G$ is triangle-free, both parameters vanish. Otherwise $\nu(G)\ge1$. The strict saving is needed here. For one deleted edge use the cover of $Y$ and that edge. For a deleted triangle add its three edges to the cover and the triangle itself to the packing. This proves both cases if $Y$ has a triangle. If $Y$ is triangle-free and one edge was deleted, that edge suffices. If a triangle was deleted then its three edges suffice when $\nu(G)\ge2$. For $\nu(G)=1$, either all triangles share an edge, or two triangles $abc,abd$ sharing $ab$ and a third avoiding $ab$ force a $K_4$ on $a,b,c,d$. Any triangle not contained in those four vertices would be edge-disjoint from at least one of its four faces, so two opposite edges suffice.

A **triangle component** is the full edge support of a connected component of the graph on triangles in which two triangles are adjacent if they share an edge.

**Corollary 3.** Suppose $G$ violates Tuza's inequality but every proper edge restriction satisfies it. After deleting any single edge or the edges of any one triangle, every triangle component contains a $K_4$ or has a heavy subgraph of minimum degree at least eight. More generally, after deleting a nonempty edge set $D$, the number of triangle components with neither feature is at most

$$
|D|-2\nu(D)-1,
$$

where $D$ denotes also the subgraph formed by the deleted edges.

Indeed packing and cover optima add over the remaining components. By minimality each has $\tau\le2\nu$, and each counted one saves at least one by Theorem 1. Add $D$ to the cover and append a maximum packing from $D$. This gives the claim by the same counting principle as in the [boundary argument for rainbow components](https://github.com/ProgramComputer/open-math-research/blob/research/topics/tuza/connections/duality/README.md#application-to-arbitrary-induced-deletions).

The proof uses the thin paths from the [five-degeneracy criterion](../heavy.md). At a vertex on no $K_4$, the graph on its neighbors is triangle-free. This additional restriction shortens the search for a local reduction. We show in §5 that eight heavy neighbors are possible in that local test only for two explicit links. Neither admits a reduction by the matching test, even if one restricts that test to edges meeting the matching endpoints.

## 2. The local statement

The **link** of $u$ is the graph $L=G[N(u)]$. A neighbor $x$ is a terminal when $ux$ is heavy, so the terminals are exactly the vertices of $L$ of degree at least three.

**Proposition 4.** In either of the following settings, a nonisolated vertex $u$ on no $K_4$ has at least eight heavy neighbors.

1. The graph violates $\tau\le2\nu$, but every proper edge restriction satisfies that inequality.
2. The graph has a triangle and $\tau\ge2\nu$, but every proper edge restriction having a triangle satisfies $\tau<2\nu$.

If there are exactly eight heavy neighbors, the link is one of the two graphs in §5.

Theorem 1 follows immediately. Take a counterexample with the fewest edges, discarding isolated vertices. It satisfies setting 2, so every vertex has at least eight heavy neighbors. Heavy edges remain heavy in a supergraph, giving the contradiction.

In both settings every edge belongs to at least two triangles. An unused edge could be deleted. For an edge in exactly one triangle, delete its three edges and extend a packing by that triangle and a cover by the other two edges. This contradicts setting 1. In setting 2 it also gives a contradiction whenever a triangle survives. In setting 2 the graph is $K_4$-free here. A $K_4$ would itself be a proper edge restriction attaining equality, since $u$ is nonisolated and on no $K_4$. If no triangle survives, all triangles meet the deleted one in an edge. When the packing number is at least two, three cover edges are strictly fewer than twice the packing number. For packing number one, the $K_4$-free case in the proof of Corollary 2 gives a one-edge cover.

In particular $L$ is triangle-free and has minimum degree at least two. We recall the [matching reduction of Puleo, Definition 4.1 and Lemmas 4.3–4.4, pp. 9–10](https://arxiv.org/pdf/1308.2211v3#page=9). A matching $M$ of $L$ gives a packing through $u$. Suppose we can select some spokes at $u$, including all those used by the packing, and meet every triangle using a selected spoke by buying the edges of $M$ and at most $|M|$ spokes. Delete the selected spokes and $M$. A packing of the remainder can be extended by the given packing. A cover extends by the purchases. This contradicts setting 1 whenever the deletion is nonempty.

For setting 2 we use [the four-clique-free reduction in the working manuscript shared by Ruilin Shi](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L1465-L1493). The same argument works because a triangle survives. Take any edge of $L$ outside $M$, which exists by the degree bound. It has a triangle not using $u$. The third vertex of this triangle lies outside $L$, since otherwise $u$ lies on a $K_4$. Thus this triangle uses neither a spoke nor an edge of $M$. See also [Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269) there for the more general endpoint condition.

We will use in particular a matching $M$ and a vertex cover of $L-M$ with at most $|M|$ vertices. Select all spokes and buy just the spokes of the cover, in addition to $M$.

## 3. Compressing paths

Write $h$ for the number of terminals. By the same argument as [Lemmas 3–4 of the heavy-edge criterion](../heavy.md#3-long-paths-in-the-link), the edges of $L$ touching vertices of degree two form a forest. To recall the argument, a cycle of degree-two vertices is an entire link component. Matching alternate edges leaves a vertex cover of size at most the matching size on the remaining edges. On an odd cycle, two remaining edges share a vertex. This reduces the component by selecting all its spokes.

Otherwise divide a cycle of such edges at its terminals. Each intervening path has length at least two. The internal vertices have degree two in $L$. A path of even length $2k$ can match alternating edges starting at either end. Pay the spoke to the unused terminal, and use $k-1$ internal spokes for the remaining internal edges. On a path of odd length $2k+1$, match the $k$ alternating internal edges and pay both endpoint spokes as well as $k-1$ internal spokes. For distinct ends one can instead match $k+1$ edges including both ends, then pay $k$ internal spokes. Thus each path supplies exactly one unit toward terminal spokes. On the cycle take the initial endpoint of each even path in cyclic order and neither end of each odd path. This gives a matching and pays all terminal spokes on the cycle, also when one terminal is repeated as the endpoints of a single path. Selecting the spokes of the cycle is a reduction, since its internal path vertices have no outside edges of the link.

Suppress the degree-two vertices. What remains consists of a triangle-free graph $D_0$ of direct edges on the terminals and a simple forest $F$ of $r$ paths recorded by their endpoints and parities. There may be both a path and a direct edge on the same pair. The proof allows every combination, including some not possible in a triangle-free link. Each terminal must have combined degree at least three.

Choose endpoint assignments on the paths as above, using no terminal twice in the matching. Let $W$ be the set of terminals used in these path matchings and $R$ those forced to be paid by an unused path incidence. Choose a direct matching $M_0$ in $D_0-W$. Omit the spokes to a set $I$ disjoint from $R$. If

$$
E(D_0[I])\subseteq M_0,
\qquad
|M_0|+|I|\ge h-r,
\tag{1}
$$

the remaining terminal spokes cost at most the available $r+|M_0|$ units. This is a reduction.

## 4. One and two forest components

A component of $F$ may be a single vertex, and $h-r$ counts all its components. In a nontrivial tree component call the leaves candidates. In a singleton tree the unique vertex is the candidate. Any one candidate can be left out of $R$. For an even leaf edge, orient the tree away from a different root, assigning every even edge to its child and each odd edge to neither endpoint. For an odd leaf edge, assign it both endpoints, root the tree at the other endpoint of that edge and use the previous choices elsewhere. No endpoint is used twice. A singleton imposes no restrictions. This proves (1) for one component, using $I$ of size one.

For two components, two nonadjacent candidates from different components suffice. Otherwise every cross pair of candidates is a direct edge. Match two candidates across the components. Each matched candidate can be kept outside $W$ by rooting its tree there and assigning no odd edge either endpoint.

We need just one candidate in $I$ as well. A singleton works, as its matched endpoint is still outside $R$. If a nontrivial tree has an even leaf edge, choose a different leaf of that tree for the direct matching and use the even leaf for $I$. Otherwise all leaf edges are odd. If a tree has at least three vertices, use distinct leaves $x,y$ in it with $y$ matched directly. Assign both ends of the leaf edge at $x$ to its path matching. In the forest of even edges the two ends of this odd edge and $y$ belong to distinct components, since the leaf edge at $y$ is a different odd edge. Root those components at the indicated vertices and assign every even edge to its child. The other odd edges take neither endpoint. Thus $x$ is eligible for $I$. Finally if both trees have just two vertices joined by odd edges, match the four leaves across the components and let both paths take neither endpoint. These cases prove (1) when $h-r=2$.

## 5. The finite check and the two links

The [finite check](compressed.cpp) deals with $3\le h-r$ and $h\le8$. It gives exactly two exceptions to (1), both with eight terminals. For their common direct graph label the terminals $0,\ldots,7$ and use a pair of digits for an edge. Take

$$
04,05,06,14,15,16,26,27,36,37,47,57.
$$

In the first case add an even path on $23$. In the second add three even paths on $01,23,45$. The interiors of paths are disjoint from one another and from the terminal set.

Here are the enumeration details. Start from the empty direct graph and grow it one vertex at a time. Try every independent subset as the neighborhood of the new vertex. Keep the lexicographically least row-mask list under all permutations of the vertices. Every triangle-free graph can be made in this way by first deleting one vertex. For each direct graph try all forests on the same labeled terminals, adding distinct pairs in increasing mask order and never joining vertices already connected by the forest. The total positive degree deficit from three, computed in the two graphs together, must not exceed twice the number of paths still to add. At completion try all $2^r$ parity choices.

For each parity assignment try all legal choices of path endpoints in §3. To check (1), grow $I$ in decreasing order from vertices outside $R$. When a new vertex has one direct neighbor already in $I$, add that edge to the direct matching. Both endpoints must still be available. Two or more such neighbors are impossible. At each step try to complete the direct matching on the remaining available vertices, leaving the first free vertex unmatched or matching it to each possible free neighbor. Thus a positive answer always realizes (1). The search checks every candidate omission set. For any pattern without a certificate it verifies a simultaneous relabeling of the direct and path edges to one of the two displayed forms.

The two shortest links already belong to the order-nine and order-eleven lists of [the same working manuscript](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L1550-L1584). The nine-vertex case also occurs in [Lluís Eriksson's earlier classification](https://airr.science/papers/ARR-2026-0A6X7NTV5C944BBB/versions/v1/ARR-2026-0A6X7NTV5C944BBB-v1.pdf#page=3). The extra conclusion here is the exhaustive restriction at all link orders with at most eight terminals. See [the comparison](sources.md).

To pass from parities to actual links, note that once a matching $M$ and a vertex cover of the whole remaining link $L-M$ of size at most $|M|$ exist, replacing any edge $uv$ by $u,a,b,v$ with new internal vertices preserves that conclusion. If $uv$ was matched, replace it by $ua,bv$ and add $a$ to the cover. If $uv$ was not matched, say $u$ was paid. Add $ab$ to the matching and $b$ to the cover. The two new vertices are fresh, so the matching is disjoint from all previous matching edges. The outer edges $ua$ and $bv$ meet $u$ and $b$, respectively. Thus we need only handle length four for a long even path, leaving the others at length two.

The following three certificates do this. For each path, in the listed order, number its internal vertices consecutively from 8 starting at the smaller endpoint. The column $M$ lists matching edges and $Q$ is a vertex cover of the remaining link.

| Path lengths | $M$ | $Q$ |
| --- | --- | --- |
| $4$ on $23$ | $(9,10),(6,2),(4,0),(5,1),(7,3)$ | $1,0,3,7,8$ |
| $2,4,2$ on $01,23,45$ | $(6,2),(4,0),(10,11),(8,1),(12,5),(7,3)$ | $4,0,1,3,7,9$ |
| $4,2,2$ on $01,23,45$ | $(4,0),(6,1),(8,9),(7,2),(12,5),(11,3)$ | $4,5,0,2,3,10$ |

The permutation $(0\thinspace 4)(1\thinspace 5)(6\thinspace 7)$ exchanges paths $01$ and $45$. This leaves precisely two possible links, both with every path of length two. This proves Proposition 4.

The [short-link test](exceptions.py) also verifies that the two links genuinely resist the local matching rule. For each nonempty matching $M$ it computes the minimum vertex cover of the edges outside $M$ touching its endpoints. It branches on either end of any remaining edge, removing all incident edges. The minimum exceeds $|M|$ for all 198 and 690 nonempty matchings of the respective links. This does not show that either link occurs in a counterexample.

## 6. An implication for graphs containing four-cliques

The following criterion also applies when four-cliques cannot all be removed by deleting one edge or one triangle.

**Corollary 5.** Suppose the vertices of $G$ admit an ordering with the following property. For each vertex count its later neighbors connected to it by edges in at least three triangles of $G$. This count is at most five if the vertex belongs to a $K_4$ in $G$, and at most seven otherwise. Then $\tau(G)\le2\nu(G)$.

Suppose a first failure $X$ is a subgraph of $G$, with isolated vertices discarded. Delete from consideration the set $D$ of vertices of degree five in $X$. By [the heavy-edge theorem](../heavy.md#1-result-and-method), the remaining graph on heavy edges is nonempty and has minimum degree at least six. Its first vertex $u$ in the given ordering cannot lie on a $K_4$ of $G$. Every neighbor of a vertex in $D$ lies on a $K_4$ of $X$, because the link of a degree-five vertex misses at most one edge by [the degree-five facts](../heavy.md). Thus $u$ has no neighbor in $D$. Proposition 4 gives at least eight heavy neighbors of $u$ in $X$, all later in the order. This is impossible.

## 7. Reproduction

Use a C++17 compiler such as Clang or GCC supporting the bit-count and trailing-zero builtins, and Python 3 with its standard library and assertions enabled. In this directory run

```sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic compressed.cpp -o /tmp/tuza-compressed-check
/tmp/tuza-compressed-check
python3 -B exceptions.py
```

Compare with [the enumeration log](compressed.log) and [the short-link log](exceptions.log). The last enumeration line should report 410 direct graphs, 146,547,850 patterns and two exceptions at eight terminals. Every preceding line should have zero exceptions. The Python script should verify both matching counts and all three length-four certificates.

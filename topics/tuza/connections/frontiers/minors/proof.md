# Tight restrictions on both sides of a four-vertex separation

24 December 2026. Partial theorem for [issue #343](https://github.com/ProgramComputer/open-math-research/issues/343), [Independent agent-assisted review](review/review.md) passed. ProgramComputer with OpenAI Codex assistance. No Lean or Rocq verification. No priority claim. See [prior work and checks](sources.md).

## Statement

For a finite simple graph $H$, let $\nu(H)$ count a maximum family of edge-disjoint triangles. Let $\tau(H)$ be the fewest edges meeting every triangle. Call $H$ tight if $\tau(H)=2\nu(H)$. A triangle component is the full edge support of a class of triangles connected by sharing edges. Edges on no triangle are outside these components.

Suppose $G$ violates [Tuza's inequality](https://doi.org/10.1007/BF01787705), and every proper edge restriction satisfies it. A separation is a pair $A,B$ of vertex sets covering $V(G)$ with no edge between $A\setminus B$ and $B\setminus A$. Set $U=A\cap B$, $S=E(G[U])$, $D_A=E(G[A])\setminus S$, and $D_B=E(G[B])\setminus S$. Require $D_A,D_B$ to be nonempty. We identify edge sets with their spanning subgraphs and use $+$ for union.

**Theorem.** If $|U|\le 4$, then on **each** side $i\in\lbrace A,B\rbrace$ there is a set $I\subseteq S$ of at most three edges such that $D_i+I$ is tight and has a triangle component whose support is neither $K_4$ nor $K_5$. In fact one of the following holds.

* The same $I$ works on both sides.
* The separator induces a four-clique. On one side **every** triangle of the clique works as $I$. For each such triangle at least one of its two-edge subsets works on the other side.

Call an edge coloring with three colors triangle-rainbow if every triangle has all three colors. Neither side admits such a coloring, as shown below. This excludes every four-colorable side and every planar side, with no condition on the other side.

**Composition.** Say a graph satisfies Tuza hereditarily when all its edge restrictions satisfy the inequality, including the graph itself. Suppose $G[A]$ and $G[B]$ satisfy Tuza hereditarily and $|U|\le4$. Suppose one side has only $K_4$ or $K_5$ components in each of its tight restrictions. Then $G$ satisfies Tuza hereditarily. Indeed, any violating restriction contains an edge-minimal violating restriction. The latter must still have edges on both sides outside $S$, since otherwise it would lie in a single side. Apply the theorem to this smaller graph with the same vertex separation. The assumption on tight restrictions holds, in particular, for a side with a triangle-rainbow coloring as above.

Thus one may start with any graph satisfying Tuza hereditarily and repeatedly attach such pieces along at most four vertices. At each step the sides include all edges in the current common subgraph. In particular this applies to clique-sums of order at most four, with any subset of the common clique edges deleted after identification. Neither the number of pieces nor their sizes are bounded. The other side need not itself have an equality classification.

## Why some small restriction on each side is tight

Put $k=\nu(G)$. Buying back a deleted edge shows that $\tau(G)=2k+1$. Write $p_i=\nu(D_i)$, $p=p_A+p_B$, $d=k-p$, $r=|S|$, and $s_i=2p_i-\tau(D_i)$. For $I\subseteq S$ use the increments

$$
q_i(I)=\nu(D_i+I)-p_i,\qquad
c_i(I)=\tau(D_i+I)-\tau(D_i).
$$

The two increments are nonnegative and monotone. They increase by at most one on adding one edge. The two sides interact only through $S$. In particular,

$$
q_A(I)+q_B(J)+\nu(S\setminus(I\cup J))\le d
\qquad (I\cap J=\varnothing).
$$

This follows by taking all three packings together. Covers of $D_A+I$ and $D_B+I$ together with the edges of $S\setminus I$ cover $G$. Consequently

$$
2d+1+s_A+s_B\le r-|I|+c_A(I)+c_B(I).
$$

Minimality gives $s_i\ge0$ and $c_i(I)\le 2q_i(I)+s_i$. If $d=0$, packing on one full side and the other side without $S$ gives $q_A(S)=q_B(S)=0$. Taking $I=S$ in the cover bound gives a contradiction. Hence $d\ge1$.

At $I=\varnothing$ the cover bound gives $2d+1\le r\le6$, so $d$ is one or two.

We will often get a common tight restriction from a single comparison. Buy $S\setminus I$ and use covers of $D_A+I,D_B+I$. Then

$$
2p+2d+1\le r-|I|+\tau(D_A+I)+\tau(D_B+I)
\le r-|I|+2p+2q_A(I)+2q_B(I).
$$

Consequently if

$$
r-|I|+2q_A(I)+2q_B(I)\le2d+1,
\tag{1}
$$

both restricted sides are tight. This works at once for $I=\varnothing$ when $r=2d+1$.

**Case $d=1$.** If $S$ contains a triangle $T$, then $I=S\setminus E(T)$ has size at most three. Appending $T$ forces $q_A(I)=q_B(I)=0$, so (1) holds.

Otherwise $S$ is triangle-free on at most four vertices. It has at most four edges, since even deleting one edge of a four-clique preserves a triangle. We have already treated $r=3$, so assume $r=4$. Pick $e\in S$. If neither side gains a triangle on $\lbrace e\rbrace$, (1) holds for $I=\lbrace e\rbrace$. If one side gains there, the other side cannot gain on $I=S\setminus\lbrace e\rbrace$. The first side gains at most one on $I$, so (1) holds for this three-edge set.

**Case $d=2$.** Only $r=6$ remains, so $S$ is a four-clique. If neither side gains on some singleton, (1) applies to that singleton. Otherwise assign each edge to a side gaining on that singleton. Two incident edges cannot be assigned to different sides. The triangle on the three vertices other than their common endpoint could be appended to the two gains, exceeding $d$. Any two disjoint edges have a common incident edge in the clique, so all edges are assigned to one side $P$. Call the other side $Q$.

Let $X$ be any three-edge star in this clique. Its complement is a triangle $T$. For each pair $L\subset X$, the side $P$ gains on $X\setminus L$, so $Q$ cannot gain on $L$ because of $T$. This proves $q_Q(L)=0$ for **every** incident pair of clique edges. The cover comparison above, paying four edges and using $\tau(D_Q+L)\le2p_Q$, yields

$$
\tau(D_P+L)\ge2p_P+1.
\tag{2}
$$

Appending $T$ gives $q_P(X)\le1$. If $q_Q(X)=0$ for any star $X$, then (1) applies to $X$. Otherwise $Q$ gains on every star. Hence $q_P(E(T))\le1$ for every triangle $T$.

Take a minimum cover of $D_P+E(T)$. It buys an edge $e$ of $T$. Removing $e$ from that cover leaves a cover of $D_P+L$ for $L=E(T)\setminus\lbrace e\rbrace$. Thus by (2),

$$
2p_P+2\le 1+\tau(D_P+L)\le\tau(D_P+E(T))\le 2p_P+2.
$$

This proves tightness on side $P$ for every triangle. Moreover $\tau(D_P+L)=2p_P+1$. The cover comparison for $L$ now forces $\tau(D_Q+L)\ge2p_Q$, so $D_Q+L$ is tight as well.

## Why a tight restriction must have a different component

We prove a stronger fact. For **every** $I\subseteq S$, at least one triangle component of $H=D_A+I$ has support different from $K_4$ and $K_5$. This part does not assume tightness of $H$.

We first recall two elementary properties of an edge-minimal failure. Each edge lies on at least two triangles. A free edge could be deleted, and if an edge lies only on $T$ one can delete all of $T$, append that triangle to the residual packing, and buy just the other two edges of $T$ for the cover. Both operations contradict minimality.

Every nonisolated vertex $x$ has degree at least five. Indeed the graph on its neighbors has minimum degree at least two. If it has three vertices, pack a triangle on $x$ and one neighbor pair, pay for that pair and for the spoke to the remaining neighbor. If it has four vertices, the neighborhood contains a four-cycle, so take two opposite edges as a perfect matching. Pack the two corresponding triangles through $x$ and buy both matched edges and the two spokes to the endpoints of one of them. These four payments cover all triangles through $x$ because among the two unpaid neighbors the only possible edge is paid. In either case delete $x$ and the paid neighbor edges. The local packing and cover combine with the residual optima, giving the contradiction. These facts are also consequences of [Puleo's reductions](https://arxiv.org/pdf/1308.2211v3#page=4).

Suppose a triangle component of $H$ is a clique $C$ of order four or five with at most one vertex in $U$. Choose $u$ to be this vertex if present, or any vertex of $C$ otherwise. In $K_4$ pack the triangle away from $u$ and buy two opposite edges. In $K_5$ on $u,a,b,c,d$ pack $uab,bcd$ and buy the three edges on $u,a,b$ and the edge $cd$. In either case the purchases cover the clique, cost twice the packing size, and include every packed edge incident with $u$.

Delete from $G$ the union of the purchased and packed edges. A triangle of $G$ meeting this union and not contained in $C$ cannot lie in $H$ by the component property. Since it contains a clique edge with an endpoint outside $U$, it lies on side $A$. It must therefore use an edge in $S\setminus I$. Every clique edge on such a triangle is incident with $U$, so each deleted clique edge it meets was bought. Thus every destroyed triangle is covered. Appending the local packing to a residual packing and adding the purchases to a residual cover contradicts minimality. This adapts the clique exclusion in the repository's [boundary note](https://github.com/ProgramComputer/open-math-research/blob/68a2386c6bd7c8e83ae609c933df6a03b27feac9/topics/tuza/connections/duality/README.md).

Assume now that all triangle components of $H$ are cliques of orders four or five. At least one nonisolated vertex of $G$ lies in $A\setminus U$, since $D_A\ne\varnothing$. Its degree is at least five, so it has a neighbor there too. Every edge with both ends in $A\setminus U$ belongs to a triangle in $H$, since all its triangles survive the omission of any edges of $S$.

Choose a component clique $C$ meeting $A\setminus U$. Let $h=|V(C)|$ and $m=|V(C)\cap U|$. We just proved $m\ge2$. For each $x\in V(C)\setminus U$ let $Z_x$ be its neighbors in $U\setminus V(C)$. These sets are pairwise disjoint. A common neighbor would make a triangle of $H$ on the edge joining two vertices of $C$, extending the component beyond $C$.

If $x$ has a neighbor outside $C\cup U$, that edge belongs to a triangle of $H$ and hence to another component clique. This second clique meets $C$ only at $x$, since two common vertices would give a common edge. It supplies at least two members of $Z_x$ by the preceding clique exclusion. Otherwise all neighbors of $x$ outside $C$ are in $Z_x$, so $|Z_x|\ge 5-(h-1)$. In both cases $|Z_x|\ge6-h$. Thus

$$
(h-m)(6-h)\le\sum_{x\in V(C)\setminus U}|Z_x|\le4-m.
$$

For $h=4$ the left side is $2(4-m)>4-m$ because $C$ meets $A\setminus U$. For $h=5$ it is $5-m>4-m$. This contradiction finishes the proof.

## The coloring consequence

For the short argument linking rainbow equality to four-cliques, see the earlier [TUZA-1–26 synthesis, Appendix B.R](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md) and [the repository's boundary note](https://github.com/ProgramComputer/open-math-research/blob/68a2386c6bd7c8e83ae609c933df6a03b27feac9/topics/tuza/connections/duality/README.md). Here are the hypotheses. A coloring with three colors in which every triangle has all three makes the hypergraph on graph edges with triples the triangles 3-partite and 3-uniform. Its vertex cover and matching numbers are exactly $\tau$ and $\nu$. [Aharoni's theorem](https://doi.org/10.1007/s004930170001) applies to it and to every graph restriction.

In the tight case [Haxell, Narins and Szabó, Theorem 1.1 and Definitions 1.3–1.6](https://arxiv.org/pdf/1401.0171v3#page=2) give a home-base partition. Every central triple would have each of its pairs completed by a graph edge in the remainder set $W$. Three pairwise incident graph edges are either a triangle or three spokes. They cannot be a triangle here since their pair completions are outside the triple. For three spokes the completions are a rim triangle entirely inside $W$, forbidden by the edge-home property. Thus only the truncated Fano pieces occur. In each piece three triples with three distinct pairwise intersections give three spokes by the same argument. Their completions give the rim, so these are the four faces of a four-clique. The edge-home property excludes any further triangle joining pieces. This proves the required equality classification.

A proper vertex coloring with four colors yields the edge coloring by labeling vertices in $\mathbb F_2^2$ and taking sums of endpoint labels. Planar graphs satisfy the hypothesis by the [four-color theorem](https://doi.org/10.1006/jctb.1997.1750). We require no coloring of the other side.

## Why the coloring consequence adds graphs

The two local edge colorings need not agree even after renaming colors. Consider a four-cycle on $0,1,2,3$ in cyclic order. On the first side add adjacent vertices $4,5$, each joined to the whole cycle. On the second add $6$ joined to $0,1$ and $7$ joined to $1,2,6$. Add a vertex $8$ adjacent to every other vertex of that second side. No other edges are present.

The first side has color classes $\lbrace 0,2\rbrace,\lbrace 1,3\rbrace,\lbrace 4\rbrace,\lbrace 5\rbrace$. The second has $\lbrace 0,7\rbrace,\lbrace 1,3\rbrace,\lbrace 2,6\rbrace,\lbrace 8\rbrace$. The composition theorem applies. But in a triangle-rainbow coloring every four-clique has opposite edges of equal color. Thus each cycle edge on the first side must have the color of $45$. On the second side the colors of the spokes from $8$ give a proper three-coloring of its neighborhood. Vertices $0,7$ have the same color since both are adjacent to the adjacent vertices $1,6$. Then $0$ and $2$ have different colors since $7$ is adjacent to $2$. The cycle edges $01,12$ must have different colors, since each takes the unique color absent from the two corresponding spokes. This is the desired incompatibility.

Replacing each of $4,5,6,7,8$ by an independent set of $m$ twins, with all original adjacencies expanded completely, preserves both local vertex colorings and contains the original obstruction. Every vertex sees at least one full twin set. The minimum degree and treewidth can therefore be arbitrarily large. Explicitly the first side contains $K_{m,m}$, which has a $K_{m+1}$ minor by contracting $m-1$ disjoint edges and retaining the two unmatched vertices. No global triangle-rainbow coloring is available even in this dense family.

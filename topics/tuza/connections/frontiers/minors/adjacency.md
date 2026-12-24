# Separations of the graph of edges joined by triangles

24 December 2026. Partial theorem for [issue #343](https://github.com/ProgramComputer/open-math-research/issues/343). [Independent agent-assisted review](review/review.md) passed. No Lean or Rocq verification or priority claim.

Let $G$ be a finite simple graph violating $\tau\le2\nu$ with every proper edge restriction satisfying that inequality. Here $\tau$ counts a smallest edge set meeting all triangles and $\nu$ counts a largest packing of edge-disjoint triangles. Call an edge restriction tight if $\tau=2\nu$ there. A triangle component is the full edge support of a class of triangles connected by sharing edges. Write $+$ for union of edge sets. Form $J$ on $E(G)$, joining two vertices whenever their edges occur together on some triangle of $G$. For $S\subseteq E(G)$, $J-S$ retains adjacencies that were witnessed by a triangle using a deleted edge. This differs from recomputing triangles of $G-S$.

**Theorem.** Let $|S|\le4$ and suppose $J-S$ has at least two components. Let $C$ be any one of them with $|C|\ge2$. Then for some $I\subseteq S$ with $|I|\le3$, $C+I$ is tight and has a triangle component whose edge support is neither a four-clique nor a five-clique. In particular $C+S$ cannot have an edge coloring with three colors that makes every triangle rainbow, by the [coloring consequence](proof.md#the-coloring-consequence).

Thus even a cut of four arbitrary graph edges cannot isolate a nonsingleton piece of that type. The opposite side and degrees are unrestricted, and the edges of $S$ can have as many as eight endpoints. The singleton exception matters because a vertex of $J$ can have just four neighbors if the corresponding edge is in only two triangles.

## Accounting and clique facts

Put $D=E(G)\setminus(C\cup S)$. No triangle of $G$ meets both $C$ and $D$. For $X=C,D$ put $p_X=\nu(X)$ and $q_X(I)=\nu(X+I)-p_X$. Put $p=p_C+p_D$ and $d=\nu(G)-p$. As in the [four-vertex proof](proof.md), the packing and cover comparisons apply because no triangle meets both exclusive sides. In particular $d\ge1$ and $2d+1\le |S|$, hence $|S|=3$ or $4$ and $d=1$. Thus

$$
\tau(G)=2p+3,\qquad q_C(I)+q_D(S\setminus I)\le1.
$$

Each gain is zero or one. If $|S\setminus I|+2q_C(I)+2q_D(I)\le3$, then both $C+I$ and $D+I$ are tight. Indeed one can buy $S\setminus I$ and take covers of both restrictions. In particular if $|S\setminus I|=2$, at least one of $q_C(I),q_D(I)$ must be one, as zero for both would give a cover of cost $2p+2$.

Assume for contradiction that every tight $C+I$ with $|I|\le3$ has only four- or five-cliques as triangle components. We use three facts about **any** graph with these supports.

1. Each edge on a triangle is in some minimum cover. In $K_4$ buy opposite edges. In $K_5$ buy the internal edges in a partition into two and three vertices. These are optimal by counting the faces each purchased edge can hit. The component optima add.
2. Restoring an absent edge that completes a triangle raises the packing number. In a triangle on the new edge the other two edges cannot belong to the same clique because that clique would already contain their closing edge. Each clique can avoid an arbitrary single edge in a maximum packing. In $K_4$ take a face away from one endpoint. In $K_5$ avoid $12$ by packing $134,235$. Three triangles would leave one unused edge, impossible by degree parity. Pack independently and append that triangle.
3. If two such graphs differ only by exchanging one edge for another, the removed edge cannot have lain on a triangle. Otherwise a four-clique on that edge leaves a diamond, two triangles sharing an edge. They remain in a common clique in the new graph, forcing the removed edge back. Also, in a **subgraph** of such a graph having the same packing number and again only these literal clique components, every original clique survives intact. Each new triangle component lies within one old clique, and each old clique must retain full packing number. A four-clique needs all four vertices. A five-clique could retain two triangles in smaller pieces only via two edge-disjoint four-cliques, impossible on five vertices.

## Three deleted vertices

Suppose $|S|=3$. Both $C,D$ are tight. For each $e\in S$ some side gains on $\lbrace e\rbrace$. Distinct edges cannot give gains on different sides, by disjoint packing. Hence all singleton gains are on a common side $P$ and the opposite side has zero gain on all proper subsets.

If $P=D$, restoring any one or two edges to $C$ gives zero gain. By fact 2 applied to $C$, no triangle uses one edge of $S$ and two edges of $C$. A triangle using two edges of $S$ and one of $C$ is also impossible because a maximum packing in $C$ can avoid that single edge. Then $C$ has no contacts to $S$ and covers of $C$ and $D+S$ cost at most $2p+2$ together.

If $P=C$, then $C+S$ has cover cost at most $2p_C+2$. For every $e\in S$, $D+(S\setminus\lbrace e\rbrace)$ has cost at most $2p_D$. Consequently $C+(S\setminus\lbrace e\rbrace)$ must cost at least $2p_C+2$, since otherwise buying $e$ as well would suffice. Thus $C+S$ is tight and no member of $S$ can belong to a minimum cover of it. This contradicts fact 1, since every singleton gains on side $C$.

## Four deleted vertices

Suppose $|S|=4$. If $q_C(\lbrace e\rbrace)=1$, put $I=S\setminus\lbrace e\rbrace$. Then $q_D(I)=0$, so both sides restricted to $I$ are tight by the cover comparison. We have $q_C(I)=1$ as the two gains cannot both be zero when buying only $e$. But $e$ creates a triangle on restoration to $C+I$, by the singleton gain. Fact 2 would give $q_C(S)\ge2$. Thus every singleton gain on $C$ is zero.

Put $F=\lbrace e\in S:q_D(\lbrace e\rbrace)=1\rbrace$. For $e\in F$, $H_e=C+(S\setminus\lbrace e\rbrace)$ has gain zero and is tight. For $f\in S\setminus F$, $C+\lbrace f\rbrace$ has gain zero and is tight, by buying the other three edges. In both instances our clique assumptions apply.

**At least two gains in $F$.** For $e,f\in F$ distinct, apply fact 3 to $H_e,H_f$. No triangle in $C+S$ can use exactly one of $e,f$. Hence every triangle involving $F$ uses all of $F$. There is at most one such triangle because two graph edges determine at most one triangle. If none exists, a cover of $H_e$ covers $C+S$ at cost $2p_C$, enough together with $D+S$.

Otherwise write the triangle as $efx$. If $x$ is on a triangle of $H_e$, fact 1 provides a minimum cover of $H_e$ containing $x$, which again covers $C+S$. If $x\in C$, then $x$ has a neighbor in $C$ in the graph $J-S$. Hence a triangle contains $x$ and another edge of $C$. It cannot be $efx$, and thus avoids $e$, giving exactly this case. The remaining possibility is that $efx$ is a triangle entirely in $S$.

Write $T$ for this triangle in $S$. Its complement in $S$ is the singleton $\lbrace z\rbrace$. Appending $T$ forbids a gain on $\lbrace z\rbrace$ on either side. Choose $e\in F\cap E(T)$. Then $C+\lbrace z\rbrace\subset H_e$ has the same packing number and both have the specified clique supports. Fact 3 implies all supported edges of $H_e$ are in $C+\lbrace z\rbrace$. The only triangle of $C+S$ containing $e$ is $T$. Thus every triangle meeting both $C$ and $S$ uses only $z$ from $S$. The smaller separator $\lbrace z\rbrace$ now separates $C$ from $D+E(T)$. This contradicts the lower bound of three on separator size from the accounting above.

**Exactly one gain, on $e$.** For each $f\ne e$ in $S$, $C+\lbrace f\rbrace$ is a subgraph of $H_e$ with equal packing number. By fact 3 every triangle of $H_e$ survives in all three subgraphs and thus lies in $C$. In particular $C$ has the specified clique supports. Now fact 2 forbids restoring $e$ to $C$ from creating a triangle. The only contacts of $C$ to $S$ could be triangles $efx$ with $x\in C$. If one exists, a packing of $C$ avoiding $x$ gives $q_C(\lbrace e,f\rbrace)=1$. Its complementary pair has zero gain on $D$ and also zero gain on $C$ because it lies within $H_e$. This contradicts the two-edge cover comparison. Without any contact the two exclusive sides separate even with the empty separator, also impossible.

**No singleton gain.** All graphs $C+\lbrace f\rbrace$ are tight with the specified clique supports. Comparing any two such graphs in fact 3 shows that none of the added edges lies on a triangle. Thus $C$ itself has these supports, and any contact to $S$ uses two edges of $S$. Since $C$ is connected in $J-S$ with more than one vertex, every edge of $C$ lies on a triangle of $C$. Pick a contact $efx$ with $x\in C$, which exists by the empty-separator argument. A maximum packing of $C$ avoiding $x$ gives $q_C(\lbrace e,f\rbrace)=1$. For the complementary pair $L$ this implies $q_D(L)=0$, so $q_C(L)=1$ by the two-edge cover comparison. Hence $q_D(\lbrace e,f\rbrace)=0$. Buy $L$. A minimum cover of $C$ containing $x$ covers $C+\lbrace e,f\rbrace$ as well, since $efx$ is the only new triangle. Together with a cover of $D+\lbrace e,f\rbrace$ the cost is at most $2p+2$, a contradiction.

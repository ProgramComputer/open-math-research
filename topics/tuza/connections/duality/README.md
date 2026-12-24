# A boundary condition for tight triangle components

[Research map](../README.md) · [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) · 24 December 2026

**Reviewed necessary conditions.** [Independent agent-assisted review](review.md) covers the boundary lemma, induced deletions and the [finite example](check.py). Lean and Rocq coverage is ⬜ None. No priority claim.

For a finite simple graph, $\nu$ is the maximum number of edge-disjoint triangles and $\tau$ is the minimum number of graph edges hitting every triangle. The target is [Tuza's inequality](https://doi.org/10.1007/BF01787705), $\tau\le 2\nu$. Throughout let $G$ be a hypothetical edge-minimal counterexample. All proper edge subgraphs satisfy the inequality by hypothesis. Deletion of a single edge costs at most one cover edge, so $\tau(G)=2\nu(G)+1$. Identify an edge set with its spanning subgraph. Call a graph tight when $\tau=2\nu$.

## Boundary lemma

Take any nonempty proper edge set $C$ of $G$. Put $F=E(G)\setminus C$. The boundary $B\subseteq C$ consists of the edges in triangles meeting both $C$ and $F$. Split $B=I\sqcup J$. The packing on $C-I$ coexists with any packing on $F\cup I$. A cover of $C-J$, all of $J$ and a cover of $F\cup I$ together cover $G$. Indeed a crossing triangle avoiding $J$ has all its $C$-edges in $I$. Thus, if $C-I$ is nonempty,

$$
1+\big(2\nu(F\cup I)-\tau(F\cup I)\big)
+2\big(\nu(G)-\nu(C-I)-\nu(F\cup I)\big)
\le |J|+\tau(C-J)-2\nu(C-I).
$$

Both parenthesized terms are nonnegative. This compares two integral optimizations on the same boundary without assuming that deleting boundary edges preserves either optimum. In particular the right side must be positive. We use this implication only for nonempty $C-I$.

For tight $C$ containing a triangle, call a set *avoidable* if some maximum packing avoids it, and *eligible* if some minimum cover contains it. The right side is

$$
2\big(\nu(C)-\nu(C-I)\big)+\big(|J|+\tau(C-J)-\tau(C)\big).
$$

The two costs vanish exactly for avoidable $I$ and eligible $J$, respectively. Such a split is impossible since an avoidable $I$ leaves at least one triangle. Equivalently, for every maximum packing of $C$ and every minimum cover of $C$, some packed boundary edge is outside the cover. More generally the very same contradiction holds for *any* nonempty packing $P$ of $C$ and cover $W$ of $C$ with $|W|\le 2|P|$ and all packed boundary edges in $W$. Take $J=B\cap W$.

### Small boundaries

If $C$ is tight and contains a triangle, then $|B|\ge 3$. At $|B|=3$ the following further restrictions hold.

* Every pair in $B$ is avoidable, and no single edge in $B$ belongs to any minimum cover of $C$.
* For every nonempty $S\subseteq B$, $\tau(C-S)=\tau(C)-|S|+1$. Deleting all of $B$ lowers $\nu(C)$ by exactly one.
* For every proper subset $I\subsetneq B$, including the empty set, $F\cup I$ is tight and $\nu(F\cup I)=\nu(G)-\nu(C)$.
* Each crossing triangle uses exactly one edge of $C$. Its two edges in $F$ occur together in some minimum cover of $F$ and meet every maximum packing of $F$.

To prove this, write $k=\nu(C)$. Every singleton is avoidable, since $2\nu(C-e)\ge\tau(C-e)\ge2k-1$. Every nonavoidable pair is eligible by the analogous inequality $2k-2\le\tau(C-S)\le2\nu(C-S)\le2k-2$. Thus a boundary of size at most two admits the forbidden split. For size three a nonavoidable pair and the remaining singleton also give such a split. Hence all pairs are avoidable and no singleton is eligible.

The full boundary is unavoidable, so $\tau(C-B)\le2k-2$. Ineligibility of every singleton gives $\tau(C-S)\ge2k-|S|+1$ for nonempty $S$. Adding back $B\setminus S$ gives the matching upper bound and proves the deletion claims. For any proper $I\subsetneq B$ the boundary inequality now has right side one, forcing both nonnegative terms to vanish. In particular $F$ is tight and the two packing numbers add. If a crossing triangle used two edges in $C$, the pair could be avoided in $C$ and the single edge avoided in $F$, giving a larger packing. In the other direction, the two edges in $F$ cannot be avoided together, since the single edge in $C$ can be avoided. The same two-edge argument makes this pair eligible in $F$.

Define $\mathcal W_b$ as the set of minimum covers of $F$ that meet every exterior pair attached to $b\in B$. Every two of these three families intersect, but all three have empty intersection. Indeed, for any proper $I\subsetneq B$, a minimum cover of $F\cup I$ has size $\tau(F)$. Its edges in $F$ already have to cover $F$, so the entire cover lies there. A common cover for all three, together with a minimum cover of $C$, would cost $2\nu(G)$.

There is a stronger constraint. Pick $b\ne c$ in $B$, and fix any exterior pair $L$ at $b$. Some member of $\mathcal W_c$ contains both edges of $L$. Indeed $F\cup\lbrace c\rbrace$ is tight. A maximum packing there avoiding $L$ could be augmented by the triangle on $b$ and $L$ and by a maximum packing in $C$ avoiding $b,c$. Thus the pair is eligible in $F\cup\lbrace c\rbrace$, and its witnessing cover is in $\mathcal W_c$.

There is an extra graph restriction in the three-edge case, namely $k\ge2$. If $k=1$, the triangles are pairwise edge-intersecting and have no common edge because $\tau(C)=2$. Two sharing $ab$, say $abc,abd$, force a triangle missing $ab$ to be $acd$ or $bcd$. Hence all four faces are present and no outside triangle can meet all four. Every edge of these faces then belongs to some minimum cover, since any two opposite edges cover all four faces. The whole boundary is unavoidable, so at least one edge of $B$ lies on a triangle. Its ineligibility gives a contradiction even if other edges of $C$ lie on no triangle.

The analogous numerical profile for $C$ alone is possible in a linear triple system. In the Fano plane on nonzero binary vectors of length three, delete lines $123$ and $145$, using binary integers for the point names. Set $B=\lbrace 1,2,3\rbrace$. Run `python3 check.py` with Python 3.8 or later. All eight deletion subsets are tested by direct enumeration. The output gives the deleted points followed by matching and covering numbers $(1,2),(1,2),(1,1),(0,0)$ at deletion sizes zero through three. This example tests the local conditions only. It supplies neither the graph realization nor the exterior $F$.

## Application to arbitrary induced deletions

Take a vertex set $U$ with $D=E(G[U])\ne\varnothing$. Let $H=G-D$. Partition its triangles into components connected by sharing edges. Use each component's full edge support as $C$. A triangle in $H$ sharing any edge with $C$ lies wholly in $C$. Thus every crossing triangle in $G$ uses an edge of $D$, and every boundary edge of $C$ is incident with $U$. The set $U$ is independent in $H$.

No such component can have literal support $K_4$ or $K_5$. Each clique meets $U$ in at most one vertex $u$, chosen arbitrarily in the clique if the intersection is empty. In $K_4$ pack the face opposite $u$ and buy two opposite edges. In $K_5$ on $u,a,b,c,d$ pack $uab$ and $bcd$ and buy all edges internal to the parts $\lbrace u,a,b\rbrace$ and $\lbrace c,d\rbrace$. These choices satisfy the general packing and cover contradiction above.

Call a component rainbow if its graph edges admit three colors making every triangle rainbow. Let $q$ be the number of rainbow components. Then

$$
q\le |D|-2\nu(G[U])-1.
$$

Indeed, every component has nonnegative slack $2\nu(C)-\tau(C)$ by minimality. Every rainbow component has positive slack by the equality result below and the excluded $K_4$ case. Component optima add independently. Covering with all of $D$ and packing a maximum family inside $D$ give

$$
2\nu(G)+1=\tau(G)\le |D|+2\nu(H)-q\le |D|+2\nu(G)-2\nu(G[U])-q.
$$

In particular when $D$ is one edge or the edges of a triangle, *every* nonempty triangle component of $H$ is tight, has at least three boundary edges, and fails the rainbow condition. This conclusion concerns each component even if the others are unrestricted. The same slack count applies to any component class with an established tightness classification by $K_4$ and $K_5$ supports.

## Prior result used for rainbow equality

The [TUZA-1–26 synthesis, §2 and Appendix B.R](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md) already derives rainbow equality and one-triangle restoration. The supporting abstract theorem is Haxell, Narins and Szabó, [arXiv:1401.0171v3, Theorem 1.1, Definitions 1.3–1.6, pp. 2–5](https://arxiv.org/pdf/1401.0171v3#page=2). Here is a direct check of its use.

Form the hypergraph on graph edges with actual triangles as triples. A rainbow coloring makes it 3-partite and it is 3-uniform, so equality of the stated integer optima gives a home-base partition. For a central triple $R$, the three matchings in Definition 1.4 complete each pair in $R$ to a triple with a third vertex in $W$. As graph edges, the three members of $R$ are pairwise incident and cannot form a triangle, since a pair uniquely determines its completion and that completion is outside $R$. Hence they are three spokes. Their three completions are the edges of the rim triangle, entirely in $W$, contrary to Definition 1.5. Thus no $R$ occurs. Each remaining truncated Fano piece gives exactly the four faces of a $K_4$. Indeed three of its triples have three distinct pairwise intersections whose edges are spokes by the same argument. Their completions give the fourth face. No parallel triples occur in a simple graph, and every triangle is within a piece. A nonempty connected triangle component therefore has precisely one piece.

## Limit and next question

The boundary inequality is a necessary condition. Compare the [two-terminal formulation](../polyhedral/README.md), where one also seeks a maximum packing and minimum cover that agree on designated edges. It has not proved that the exceptional three-edge boundary is impossible. A concrete next step is to test whether the three exterior pairs can simultaneously block maximum packings in $F$ while every proper transfer $F\cup I$ stays tight and the three boundary edges are all ineligible in $C$. This is the first size where the elementary avoidance and eligibility argument alone stops.

On 24 December 2026 the indexed searches included `Tuza triangle categorical product Ryser`, `Tuza cover-critical triangle hypergraph`, `home-base Haxell Narins Szabo`, `Tuza tight K4 K5 equality`, `site:github.com Tuza tripartite tight rainbow` and `site:x.com Tuza home-base triangle`. The indexed GitHub and X coverage is incomplete. The [Magicalliuning notes](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4) also discuss tight deletions and single-edge avoidance, and the [TUZA synthesis](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md) studies blocker pairs and tight residuals. No novelty claim is made.

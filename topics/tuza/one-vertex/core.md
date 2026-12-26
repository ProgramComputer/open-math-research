# Four colors with nonbipartite row supports are necessary

This continues [the reduction through Proposition 8](proof.md). No formal verification or priority claim.

**Theorem 9.** Let $G$ be a finite simple graph with a vertex $z$ and a partition of its other vertices into a triangle-free induced graph on $A$ and an independent set $S$. For each $t\in S$ adjacent to $z$, consider the graph induced on the neighbors of $t$ in $A$. If at most three of these graphs are nonbipartite, then $\tau(G)\le2\nu(G)$.

We use the earlier terminology of rows $A$, colors $S$ and positive colors $t$ with $zt$ present. Call the graph induced by the row neighbors of $t$ its support. A bipartite support permits a matching reduction when $zt$ is absent. We will apply this locally, to a graph in which the loss of that edge leaves the entire packing and covering bound tight.

## 1. Keeping the ambient graph fixed

The stated restriction on supports passes to subgraphs retaining $z$ and the partition. For the proof by contradiction choose the smallest counterexample to Theorem 9 and repeat [Lemmas 2–7 and Proposition 8](proof.md). In those arguments, when minimizing the number of rows of $R$, restrict to subgraphs of this counterexample $G$ retaining $z$, with their inherited partition and strictly fewer vertices than $G$. This family suffices. Every inductive bound in the argument is applied to such a subgraph. In particular, testing a sensitive absent edge can involve a graph outside the family, but the argument does not apply the inductive bound to that graph.

Call a subgraph *smaller* below if it belongs to this family and has strictly fewer rows than $R$. By the choice of $R$, in every smaller tight graph with all the edges from $z$ to its rows, no missing row-color edge at a row of positive row-degree can be sensitive.

**Lemma 10.** There are two disjoint pairs of colors $C,D$, each of size two, such that for every $c\in C$ and $d\in D$ there is a smaller graph $F$ with all edges from $z$ to its rows and with positive colors $c,d$, for which both $F$ and $Q=F-zc-zd$ are tight and $\nu(F)=\nu(Q)+1$.

**Proof.** Use the unused row edge $ab$ and the maximum matching of $L'$ from Proposition 8. Each of $a,b$ must have an unmatched neighbor. Otherwise the last payment in §4 of the reduction can omit the edge from $z$ to that row, saving one. All row neighbors are matched by Lemma 6. Thus the unmatched neighbors are colors, and they are distinct since $L'$ is triangle-free. At $a$ take its matched color and one unmatched neighboring color to form $C$. At $b$ do the same for $D$. Replacing either or both matching edges by these alternatives gives maximum matchings realizing all four choices. Apply Proposition 8 to each choice. $\square$

## 2. Structure of a minimal pair

Fix $c,d$ from Lemma 10. Choose $F$ as in that lemma with the fewest rows, breaking ties by the fewest edges. We retain the notation $Q=F-zc-zd$. All row graphs and bipartite graphs $T_x$ are the same in $Q,F$. The positive colors in these two graphs differ only by $c,d$.

We will use two consequences of tightness. First, any exact reduction in either graph with $h$ packed triangles and a cover cost of $2h$ leaves a tight graph and decreases the packing number by exactly $h$. Indeed the inequalities between $2\nu$ and $\tau$ in the original and remaining graphs must all be equalities. If the reduction can omit one paid exterior edge whenever a cover of the remainder with that edge restored is available, then that edge is sensitive in the remainder. Second, a reduction deleting at least one row and working identically in $F$ and $Q$, keeping both distinguished edges in the remainder of $F$ and all surviving row spokes to $z$, contradicts the minimal number of rows in $F$.

**Lemma 11.** Every $T_x$ has a matching saturating $A_x$. Every row with a row neighbor has at least two. Each of $c,d$ sees a row with a row neighbor.

**Proof.** If a row is deficient, take a maximum matching at that row and choose an unmatched row neighbor. The two-row reduction in Lemma 4 works identically in $Q$ and $F$, since it uses only vertical triangles and the triangle on these two rows and $z$. Thus each $T_x$ has the claimed saturation.

Suppose $x$ has no row neighbor. If it sees a positive color $t$ of $Q$, use $xzt$, pay $xz,zt$ and pass to the graph without $x,zt$ in both cases. Otherwise $x$ participates in no triangles of $Q$. We have

$$
\nu(Q+zc)=\nu(Q+zd)=\nu(Q)+1
$$

by Proposition 8, or directly from tightness and the unit cost of adding an edge. If $xc$ is present but $xd$ is absent, a maximum packing of $Q+zd$ can be enlarged in $F$ by $xzc$, a contradiction. The symmetric case is identical. If neither is present delete $x$ in both graphs. Thus any isolated row in the row graph sees both $c,d$. There is at most one such row, since two of them permit adding two triangles to a maximum packing of $Q$. If such an $x$ exists, $\tau(F-x)\ge\tau(F)-1$ by the payment $xz$. Hence $\nu(F-x)=\nu(F)$. Any maximum packing of $F-x$ must use both $zc$ and $zd$, or it could be enlarged at $x$. This proves that both colors see a nonisolated row. If there is no isolated row the same conclusion follows from their packing gains over $Q$.

Finally suppose $x$ has a single row neighbor $y$. At least one vertical triangle $xyt$ exists by saturation. If it is unique, pack it, pay $xz,yt$ and pass to the graph without $x,yt$. This works in both graphs. If $x$ has at least two vertical triangles and it sees a positive color $r$ of $Q$, choose a vertical triangle $xyt$ with $t\ne r$. Pack it and $xzr$, and pay $xy,xz,yt,zr$. This too works in both graphs.

It remains that $x$ has a vertical triangle $xyt$ but no positive color in $Q$. Work in $Q$ alone. Delete $x$ and $yt$ after packing $xyt$ and paying $xy,yt$. The edge $yt$ is sensitive in the tight remainder, since $xy$ alone meets every triangle at $x$. Therefore $y$ has no remaining row neighbor, by minimality of $R$. But $t$ is not positive in $Q$, so restoring $yt$ in the remainder then creates no triangle. This contradicts sensitivity. $\square$

**Lemma 12.** For each nonisolated row $x$ the following assertions hold.

1. $|S_x|=d_x$.
2. Every perfect matching of $T_x$ has an edge-disjoint perfect matching.
3. At least two colors at $x$ are positive in $Q$.

**Proof.** Suppose a saturation of $A_x$ leaves a positive color $t$ of $F$ unmatched. Add $xzt$ to the vertical triangles of the matching. Pay the matching edges, all edges from $x$ to $A_x$, and $xz,zt$. The tight remainder after deleting $x$, the matching and $zt$ has all surviving row spokes to $z$. Each matching edge is sensitive, because the row spokes from $x$ and $xz$ already cover the triangles at $x$. Its row endpoint retains a row neighbor by Lemma 11. This contradicts minimality of $R$.

If $|S_x|>d_x$, follow alternating paths from an unmatched color, taking nonmatching edges toward rows and matching edges toward colors. Every reachable color can be left unmatched by a saturation by toggling a path. All are therefore inactive in $F$. The reachable colors have fewer neighbors in $T_x$ than members, since those neighbors are matched to all but the starting color among the reachable colors. None of these colors has degree zero in $T_x$, since such an inactive edge from $x$ could be removed in both graphs without changing their triangles, contrary to the tie-break on $F$.

Choose an inclusion-minimal nonempty subset $I$ of these colors with at most $|I|$ neighbors. Its neighbor set $J$ has size $|I|$ by minimality, and there is a perfect matching $M$ between $I,J$ by Hall's theorem. Delete $M$ and all edges from $x$ to $I\cup J$. Pack the triangles at $x$ given by $M$ and pay $M$ and the edges from $x$ to $J$. The latter alone cover every triangle through the deleted edges at $x$, because $I$ consists of inactive colors. The edges of $M$ are therefore sensitive in the tight remainder. Each row in $J$ retains a row neighbor by Lemma 11. This again contradicts minimality of $R$, proving part 1.

For part 2 take a perfect matching $M$ of $T_x$. If $T_x-M$ has no perfect matching, take a vertex cover there of size at most $d_x-1$ by König's theorem. Pack the triangles of $M$ and pay $M$, $xz$ and the edges from $x$ to this vertex cover. The cost is at most $2d_x$, and the reduction works in both $F$ and $Q$. This contradicts the minimal number of rows in $F$.

For part 3 work in $Q$. If no color at $x$ is positive, use $M$ for the packing, pay $M$ and all edges from $x$ to $A_x$ and delete $x$ and $M$. If $t$ is the only positive color at $x$, replace the matching pair using $t$ by $zt$, pack the corresponding triangles and pay these new matching edges together with the same row edges at $x$. In either case at least one original matching edge remains since $d_x\ge2$. Each such edge is sensitive in the tight remainder. The row endpoint still has a row neighbor, a contradiction. $\square$

## 3. Why each distinguished color needs a nonbipartite support

**Lemma 13.** Let $H$ be the graph induced in $F$ by the rows seeing $c$ and having a row neighbor. It is nonempty and every nonempty independent set of $H$ has strictly more neighbors than members.

**Proof.** Nonemptiness follows from Lemma 11. Every row in $H$ has row-degree at least three in $F$, since it sees the two positive colors in $Q$ from Lemma 12 as well as $c$, and its color count equals its row-degree. Moreover every such row has at least two neighbors in $H$, since the two edge-disjoint perfect matchings at the row use $c$ at distinct neighbors.

Suppose an inclusion-minimal nonempty independent set $I$ of $H$ has at most $|I|$ neighbors. Its neighbor set $J$ has size $|I|$ by minimality, and there is a perfect matching $M$ between $I$ and $J$. In $Q$ the color $c$ is inactive. Delete $M$ and the edges from $c$ to $I\cup J$. Pack the triangles with center $c$ and matching edges in $M$, and cover with $M$ and the edges from $c$ to $J$. These last edges alone meet every triangle touching a deleted edge at $c$, since $I$ is independent in $H$ and every row neighbor of $I$ seeing $c$ belongs to $J$. The remainder $Q'$ is tight. In addition every $xy\in M$ is sensitive in the sense that

$$
\tau(Q'+xy)=2\nu(Q')+1.
$$

Indeed any saving would carry back to $Q$ by omitting the payment $xy$.

Fix such an $xy$. In $Q'$ every nonisolated row still has at least two row neighbors, since those losing a row neighbor had at least three. At $x$ specifically, one row neighbor and one color have been lost, so the two parts of its bipartite graph $T_x'$ still have equal size. There is at least one edge of $T_x'$. Each surviving row neighbor originally had at least two compatible colors at $x$ by Lemma 12, and only $c$ could have been lost.

If $T_x'$ lacks a perfect matching, take a maximum matching using a row endpoint and pair $x$ with an unmatched row as in Lemma 4. That reduction leaves a smaller tight graph in which the edges of the first matching, at $x$, are sensitive. Each of their row endpoints retains a row neighbor. Indeed, it lost only $x$, since adjacent rows have no common row neighbor. This contradicts the minimality of $R$.

Otherwise take a perfect matching $N$ of $T_x'$ and let $p=|N|$. Pass to $Q''=Q'-x-N$. Append $p$ triangles of $Q'$ using $N$. Extend a cover even to $Q'+xy$ by taking $N$, all $p$ edges from $x$ to colors in $Q'$, and $xz$. These last $p+1$ edges meet every triangle at $x$, including those using the restored edge $xy$. Here we use that a restored row edge in $F$ cannot complete a triangle of three rows. Consequently

$$
2\nu(Q')+1=\tau(Q'+xy)\le\tau(Q'')+2p+1\le2\nu(Q')+1.
$$

This forces $Q''$ to be tight and every member of $N$ sensitive there. Each row endpoint still has a row neighbor, again contradicting the minimality of $R$. $\square$

**Conclusion of Theorem 9.** A nonempty bipartite graph has an independent set with at most as many neighbors as members, by choosing a larger part. Lemma 13 therefore gives a nonbipartite subgraph of the support of $c$ in $G$. The same proof applies to $d$. Lemma 10 lets us use every one of its four distinct colors, contradicting the hypothesis of Theorem 9. $\square$

## Scope

The proof uses no degree bound or bound on the number of colors. The remaining case of [Target 1](proof.md) has at least four positive colors with nonbipartite supports. A failure would force a simultaneous pair of tight graphs with the stronger condition on each of the two indicated supports in Lemma 13. The unrestricted conjecture remains open.

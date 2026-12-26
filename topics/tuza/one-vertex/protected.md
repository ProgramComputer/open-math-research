# A single additional vertex above an independent triangle transversal

Proposed proof for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. Partial theorem for the original graph conjecture. [Independent mathematical review](protected-review.md) passed. No formal verification claim.

## 1. Result and strategy

All graphs are finite and simple. Let $\nu(G)$ be the maximum number of pairwise edge-disjoint triangles and $\tau(G)$ the minimum number of edges meeting every triangle. [Zsolt Tuza](https://doi.org/10.1007/BF01787705) asked whether $\tau(G)\le 2\nu(G)$ always holds.

**Theorem 1.** Suppose $V(G)$ has a partition $\lbrace z\rbrace ,A,S$ such that $G[A]$ is triangle-free and $S$ is independent. Then $\tau(G)\le 2\nu(G)$.

We allow either $A$ or $S$ to be empty. The edges between parts are arbitrary. Equivalently, deleting a single vertex leaves a graph in which an independent set meets every triangle. The additional vertex may create four-cliques and may have arbitrarily many neighbors.

Call the vertices of $A$ rows and those of $S$ colors. A color is positive if adjacent to $z$ and inactive otherwise. Each triangle avoiding $z$ uses two rows and one color. We call these triangles vertical. At a row $x$, write $A_x,S_x$ for its sets of row and color neighbors and put $d_x=|A_x|$. The graph $T_x$ between $A_x,S_x$ has edges $wc$ exactly when $xwc$ is vertical. This bipartite graph accounts for all triangles at $x$ except those using $z$.

We use the matching construction at a vertex, as in [Puleo, Lemma 4.4](https://arxiv.org/pdf/1308.2211v3#page=10). A matching of size $r$ in $T_x$ supplies $r$ vertical triangles to a packing. A minimum vertex cover of $T_x$ has size equal to the maximum matching size by König's theorem. The edges from $x$ to that vertex cover meet every vertical triangle at $x$. If we delete $x$ and the matching from the graph, paying for the matching as well suffices to extend any cover as far as vertical triangles are concerned.

The extra triangles through $z$ may cost one edge too many. Our key point is that the same packing size can often be attained in two ways. For a packed $xyt$, where $y$ is a row and $t$ a color, we can sometimes pack $xyz$ instead. In the remaining graph this exchanges the missing edge $yt$ for $yz$. A first failure forces equality in the covering bound for **both** remainders, while putting back both edges costs one extra cover edge. This pair of equalities can be passed to a smaller graph. If this descent ends at a leaf, the covering choices at the leaf resolve the discrepancy.

## 2. Two tight graphs from a first failure

Choose a counterexample $G$ with the fewest vertices. Any graph of the stated form on fewer vertices satisfies Tuza's bound, even if it is obtained using additional edge changes.

**Lemma 2.** Every row of $G$ sees $z$, has at least two row neighbors and has a matching in $T_x$ saturating all its row neighbors.

**Proof.** If $xz$ is absent, take a maximum matching $M$ of $T_x$. Pass to $G-x-M$ and use the matching reduction in §1. The cost is $2|M|$ for $|M|$ triangles, contradicting minimality. Thus every row sees $z$. If a row neighbor $w$ is unmatched by $M$, add $xwz$ to the packing, delete $wz$ as well and pay the two additional edges $xz,wz$. This again contradicts minimality.

If $d_x=0$, every triangle at $x$ uses $xz$. Delete $x$ if it lies in no triangle. Otherwise pack one triangle at $x$ and pay $xz$ and the opposite edge, deleting $x$ and that opposite edge. If $d_x=1$ with row neighbor $y$, there is at least one vertical triangle $xyt$. If $x$ has no positive color, pack $xyt$, pay $xy,yt$ and use $G-x-yt$. If there are $xyt$ and $xzs$ with $t\ne s$, pack both, pay $xz,xy,yt,zs$ and use $G-x-yt-zs$. In the remaining case there is just one vertical triangle $xyt$. Pack it, pay $xz,yt$ and use $G-x-yt$. Each reduction contradicts minimality. $\square$

Call a graph $R$ tight if $\tau(R)=2\nu(R)$. For the descent consider graphs $R$ on fewer vertices than $G$ with the given type of partition and all row spokes to $z$ present. For a missing row-color edge $yt$ require

$$
\tau(R)=2\nu(R),\qquad
\tau(R+yt)=2\nu(R)+1,\qquad
\nu(R+yt-yz)=\nu(R). \tag{1}
$$

In particular $R^\ast=R+yt-yz$ is tight. Deleting $yz$ lowers the cover number by at most one, and the bound applies to $R^\ast$ by its order.

**Lemma 3.** There is an instance of (1) with $d_y\ge1$.

**Proof.** There must be a row in $G$, since $G$ has triangles. Choose any row $x$, take a matching $M$ saturating $A_x$ and set $R=G-x-M$. We append the $d_x$ triangles given by $M$. A cover of $R$ extends by paying $M$, all row edges at $x$ and $xz$. Therefore

$$
2\nu(G)+1\le\tau(G)\le\tau(R)+2d_x+1
\le2\nu(R)+2d_x+1\le2\nu(G)+1.
$$

There is equality throughout. For any $yt\in M$ restoring that edge must raise $\tau(R)$ by one. Otherwise we can omit its payment, since all triangles at $x$ are hit by the other payments. Moreover a packing of $R+yt-yz$ extends by $d_x$ triangles using $xyz$ in place of $xyt$. This proves the upper bound on the last number in (1), and its lower bound follows from the cover number and the smaller order. Finally $d_y\ge1$ in $R$ by Lemma 2. $\square$

The path $yzt$ satisfies (1) when $d_y=0$. Restoring $yt$ makes a triangle and removing $yz$ destroys it. This explains why the restriction in Lemma 3 matters.

Choose an instance of (1) with $d_y\ge1$ having the fewest rows. In the following arguments neighbor sets refer to $R$ unless explicitly specified. We will use the following endpoint fact even for smaller instances of (1) where the indicated row has no row neighbor.

**Lemma 4.** Suppose a tight graph $B$ on fewer vertices than $G$ has a row $w$ with no row neighbor, with $wz$ present, and with $\tau(B+ws)>\tau(B)$ for a missing color edge $ws$. Then $s$ is positive and $w$ has no positive color in $B$.

**Proof.** Restoring $ws$ can only add $wzs$, so $s$ must be positive. If $w$ already had a positive color $c$, pack $wzc$, pay $wz,zc$ and pass to $B-w-zc$. This gives a cover even of $B+ws$ of cost at most $2\nu(B)$, since $wz$ covers the new triangle. $\square$

## 3. When every row neighbor can be matched

**Lemma 5.** The graph $T_y$ does not have a matching saturating $A_y$.

**Proof.** Suppose $M$ saturates $A_y$ and put $B=R-y-M$. The same cover as in Lemma 3 extends even to $R+yt$, since the newly added triangles all contain $y$ and use $yz$ or a row edge at $y$. The same packing extends into $R$. Thus

$$
2\nu(R)+1=\tau(R+yt)\le\tau(B)+2d_y+1
\le2\nu(B)+2d_y+1\le2\nu(R)+1.
$$

Each $wc\in M$ satisfies (1) in $B$. Indeed its payment is necessary by equality, and we can replace $ywc$ by $ywz$ in the packing extension into $R$, exactly as in Lemma 3.

Consequently every $w\in A_y$ has no remaining row neighbor by minimality. Lemma 4 gives that its assigned color $c_w$ is positive and is the only positive color at $w$ in $R$. Since the argument applies to every saturation, $c_w$ is the only common color of $y,w$. Otherwise an additional common color would be inactive and could replace $c_w$ in the matching, since all assigned colors are positive.

There is no additional positive color $b$ at $y$ outside the matching. Otherwise we could pack the matching triangles and $yzb$, paying $M$, all row edges at $y$, $yz$ and $zb$. This covers all deleted triangles even in $R+yt$ at cost $2(d_y+1)$, using the smaller graph $R-y-M-zb$. It contradicts (1).

The rows $\lbrace y\rbrace \cup A_y$ now form a star component of $R[A]$. Pack its $d_y$ vertical triangles and delete these rows. None of the packed edges is exterior to the rows being deleted. To cover the triangles of $R+yt$ meeting those rows there are two cases.

* If $t$ is inactive, take each $yw$ and each $zc_w$. All vertical triangles in the component use a row edge. The listed edges to $z$ cover every positive color there.
* If $t$ is positive, it is distinct from every $c_w$ since $yt$ was missing. No leaf sees $t$. Take $yz$ and all $wc_w$. These hit every triangle through $y$ or a leaf, including the new triangle at $yt$.

The two costs are $2d_y$ and $1+d_y\le2d_y$. Both contradict (1). $\square$

## 4. The extra matching edge

Write $r<d_y$ for the maximum matching size in $T_y$, and $T_y^+$ for the bipartite graph obtained by restoring $yt$ in $R$, so its color side now includes $t$.

**Lemma 6.** The maximum matching size in $T_y^+$ is $r+1$.

**Proof.** It increases by at most one. Choose a maximum matching $M$ in $T_y$ and an unmatched row $w$. If the size stayed $r$, then in $R$ we could pack the matching triangles and $ywz$. In $R+yt$ we could pay $M$, $yz,wz$ and the edges from $y$ to a vertex cover of size $r$ of $T_y^+$. The smaller graph in both comparisons is $R-y-M-wz$. This contradicts (1). $\square$

Let $W$ consist of the row neighbors $w$ of $y$ seeing $t$ which can be left unmatched in some maximum matching of $T_y$. It is nonempty by Lemma 6, since deleting the edge at $t$ from a maximum matching of $T_y^+$ gives just such a matching.

We use the following observation twice. If removing edges and vertices from a tight graph $U$ gives a graph $V$ on fewer vertices than $G$, and we can append $k$ triangles to a packing and extend a cover for at most $2k$, then

$$
2\nu(U)=\tau(U)\le\tau(V)+2k\le2\nu(V)+2k\le2\nu(U).
$$

Consequently $V$ is tight and its packing number has fallen by exactly $k$.

**Lemma 7.** Every $w\in W$ has $y$ as its sole row neighbor and $t$ as its sole positive color.

**Proof.** Choose a maximum matching $M$ of $T_y$ leaving $w$ unmatched. There are two reductions. Their remainders differ only in the exchange required by (1).

* In $R^\ast=R+yt-yz$ pack the vertical triangles at $y$ of $M\cup\lbrace wt\rbrace$. By Lemma 6 this matching is maximum. Pay the matching edges and the edges from $y$ to a minimum vertex cover of $T_y^+$. The remainder is $B=R-y-M-wt$.
* In $R$ pack the triangles of $M$ and $ywz$. Pay $M$, $yz,wz$ and the edges from $y$ to a minimum vertex cover of $T_y$. The remainder is $R-y-M-wz=B+wt-wz$.

Each packs $r+1$ triangles and costs $2(r+1)$. Both starting graphs are tight with equal packing numbers, so both remainders are tight with equal packing numbers. Restoring $wt$ in $B$ must increase the cover number. Indeed the first reduction covers every triangle at $y$ by edges from $y$ to the vertex cover, independently of $wt$. If its payment could be omitted, tightness of $R^\ast$ would fail. Thus $B,wt$ satisfies (1), with all its surviving row spokes to $z$ intact.

By minimality, $w$ has no row neighbor in $B$. Lemma 4 shows that $t$ is positive and $w$ has no other positive color, since $M$ avoids $w$. $\square$

## 5. Eliminating the last leaves

**Lemma 8.** For $w\in W$ there is no vertical triangle through $yw$ in $R$.

**Proof.** Suppose $ywc$ is one. Here $c\ne t$. In both $R$ and $R^\ast$ pack $ywc$ and $wzt$, and pay $yw,wz,yc,zt$. These payments cover all triangles at $w$ even in $R+yt$, since $w$ has only one row neighbor. Set $D=R-w-yc-zt$.

The two reductions leave $D$ and $D+yt-yz$. Both are tight, with equal packing numbers reduced by two. A cover of $D+yt$ extends to $R+yt$ at the same additional cost four, so $2\nu(D)+1=\tau(R+yt)-4\le\tau(D+yt)\le\tau(D)+1=2\nu(D)+1$ by (1). Thus $D,yt$ satisfies (1). Row $y$ must still have a row neighbor. Otherwise restoring $yt$ cannot create a triangle, since $zt$ was deleted. This contradicts minimality. $\square$

There is exactly one member $w$ of $W$. Indeed two such rows $w_1,w_2$ have no vertical triangle in $R$ by Lemma 8. Their only triangles use $yz$ or $zt$ by Lemma 7. Pack $yw_1z,w_2tz$. Pay $yz,zt$ and delete both rows and the paid edges. The smaller bound gives $\tau(R)\le2\nu(R)-2$, contradicting tightness.

**Lemma 9.** A minimum vertex cover $K$ of $T_y$ can include every row neighbor of $y$ that sees $t$, except $w$.

**Proof.** In any bipartite graph there is a minimum vertex cover containing all vertices on the row side that are matched in every maximum matching. Start with a maximum matching. From all unmatched rows, follow edges outside the matching toward colors and matching edges back to rows. Each reached row can be left unmatched by toggling such a path. No unmatched color is reached, by maximal size. The unreached rows and reached colors form a vertex cover, with exactly one endpoint of each matching edge and no unmatched vertex. Thus it is minimum and contains all always-matched rows. Apply this to $T_y$ and use the definition of $W$. $\square$

**Conclusion.** Take a maximum matching $M$ of $T_y$ leaving $w$ unmatched. Pack the triangles of $M$ and $ywz$ in $R$. Delete $y,w$ and $M$. No further exterior edge is used by this packing. For a cover of $R+yt$ pay

$$
M,\qquad \lbrace ya:a\in K\rbrace ,\qquad yz,\qquad wt.
$$

The first two groups account for the deleted matching and all original vertical triangles at $y$. Every new vertical triangle $yut$ has $u\in K$ by Lemma 9 or $u=w$, when $wt$ pays for it. Every triangle at $y$ through $z$ uses $yz$. At $w$, the only triangle missing $y$ is $wzt$ by Lemma 7, and $wt$ covers it. Thus the total extension costs $2r+2$ for $r+1$ additional triangles. It gives $\tau(R+yt)\le2\nu(R)$, contradicting (1). This proves Theorem 1. $\square$

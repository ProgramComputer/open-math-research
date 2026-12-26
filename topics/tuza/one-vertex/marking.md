# A local condition on every first failure of the triangle packing bound

Research argument for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. Partial result. No formal verification or priority claim.

## 1. Bootstrap from the odd wheels

For a finite simple graph $G$, let $\nu(G)$ denote the maximum number of edge-disjoint triangles and $\tau(G)$ the minimum number of edges meeting all triangles. [Zsolt Tuza](https://doi.org/10.1007/BF01787705) asked whether $\tau(G)\le 2\nu(G)$ holds for every graph. The link of a vertex is the graph induced by its neighbors. Call $G$ a **first failure** if it violates the bound and every proper subgraph satisfies it.

**Theorem 1.** In a first failure, delete **any** vertex $z$ to obtain $H$. Mark all vertices with nonbipartite link in $H$. These are exactly the centers of odd wheels in $H$ since a graph is bipartite if and only if it has no odd cycle. Here a wheel is a subgraph, with rim length three allowed. Repeatedly mark the last vertex of any triangle in $H$ with two marked vertices. Then every vertex of $H$ becomes marked.

Equivalently, there cannot be a nonempty set $A$ of vertices of $H$ with both these properties.

* Each member has a bipartite link in $H$.
* No triangle of $H$ meets $A$ in exactly one vertex.

Indeed the vertices left unmarked would give such a set. Conversely no member of such a set can be marked first. There is no restriction on triangles disjoint from $A$. The equivalence also shows that the conclusion is independent of the order of marking.

Suppose otherwise and fix $A$. Call its members active. All remaining vertices of $H$ are called inactive, even if some have bipartite links. Keep these labels in every subgraph. A triangle missing $z$ will be called a base triangle. All links used for matching will be at active vertices with $z$ omitted. Their edges have at least one active endpoint by the second condition.

The [matching reduction](https://arxiv.org/pdf/1308.2211v3#page=10) in a bipartite link pays two edges for each packed triangle. The extra triangles at $z$ can require one more edge. We first show that in a first failure two different choices in the packing force equality for two smaller graphs. The difference between these graphs is a single exchange of incident edges. When this exchange reaches an inactive vertex we may lack a bipartite link for the next step. The main argument works at both active endpoints of the preceding edge. The two local matchings have disjoint edges because a shared edge would give a four-clique in $H$ containing an active vertex.

## 2. Reduction and equality conventions

We work inside the first failure. The bound holds for every proper subgraph. Every edge of $G$ lies in at least two triangles. A triangle-free edge could be deleted. For an edge in a single triangle, delete all three edges, pack that triangle and pay the other two edges for the cover. This meets every triangle affected by the deletion. It follows that every edge of $H$ lies in a base triangle. The graph has no isolated vertices by minimality. No active vertex belongs to a four-clique of $H$, since such a clique gives a triangle in its link.

In a reduction to a smaller graph, we append a specified packing disjoint in edges from that smaller graph, and pay specified edges covering all triangles lost in the reduction. A graph $B$ is tight if $\tau(B)=2\nu(B)$. In a tight graph, appending $h$ triangles and paying at most $2h$ edges forces equality, with a tight remainder of packing number $\nu(B)-h$. Also any given edge in a tight proper subgraph can be avoided by a maximum packing. Indeed deleting that edge lowers the cover by at most one, so it cannot lower the packing number, by the bound on the smaller graph. This argument also applies when that edge is absent, with no deletion needed.

For a missing edge $yt$ of a graph $R$, use the three equalities

$$
\tau(R)=2\nu(R),\qquad
\tau(R+yt)=2\nu(R)+1,\qquad
\nu(R+yt-yz)=\nu(R). \tag{1}
$$

The edge $uz$ at a vertex $u$ will be called its spoke. We require that $R+yt$ is a proper subgraph of $G$ retaining $z$, that $yt$ belongs to $H$, that $y$ is active, and that $R$ retains all spokes to $z$ at surviving active vertices. Then $R^\ast=R+yt-yz$ is tight as well, since deleting $yz$ from $R+yt$ lowers the cover by at most one.

Here and below, a matching of a link at $x$ is packed by adjoining $x$ to each of its edges. For a vertex cover of the link we buy the edges from $x$ to its members. We use König's theorem, equating maximum matching and minimum vertex cover sizes in a bipartite graph.

**Lemma 2.** Every active vertex sees $z$. At any active $x$, if $M$ is a maximum matching in the link of $x$ in $H$, then for each $yt\in M$ with $y$ active, the graph $R=G-x-M$ satisfies (1).

**Proof.** If $x$ misses $z$, pack $M$, pay $M$ and the edges from $x$ to a minimum vertex cover of the link. The bound on $G-x-M$ contradicts failure. Now the additional payment $xz$ suffices for the extra triangles at $x$, so with $p=|M|$ we obtain

$$
2\nu(G)+1\le\tau(G)\le\tau(R)+2p+1
\le2\nu(R)+2p+1\le2\nu(G)+1.
$$

Every payment for an edge $yt\in M$ must be necessary, since all triangles at $x$ are already hit by the payments incident with $x$. Thus restoring $yt$ in $R$ raises its covering number by one. A packing of $R+yt-yz$ extends into $G$ using $xyz$ instead of $xyt$ and the other $p-1$ matching triangles. Its size is at most $\nu(R)$ and the lower bound follows from its cover number. $\square$

**Lemma 3.** Condition (1) is impossible when $t$ is inactive and $zt$ is absent.

**Proof.** Take such an instance with the fewest vertices. Restoring $yt$ must create a base triangle $ywt$, since $zt$ is absent. Then $w$ is active. Take a maximum matching $M^+$ in the base link at $y$ of $R+yt$ using an edge $ut$ at $t$. This is possible by replacing a matching edge if $t$ was unmatched. Again $u$ is active.

Apply the exact matching reduction at $y$ in $R^\ast$. It has no $yz$. Pack $M^+$ and pay the matching edges and the edges from $y$ to a minimum vertex cover of its base link. Thus $B=R-y-M^+$ is tight, $\nu(B)=\nu(R)-|M^+|$, and restoring $ut$ raises $\tau(B)$, by the same payment argument as in Lemma 2. In $R$, use $yuz$ instead of $yut$. A packing in $B+ut-uz$ extends by $|M^+|$ triangles. This proves (1) for $B,ut$, with the same inactive endpoint still missing $z$, a contradiction. $\square$

**Corollary 4.** Every vertex in $U=A\cup N_H(A)$ has its spoke to $z$. Here $N_H(A)$ is the union of the neighborhoods of vertices in $A$.

**Proof.** If an inactive vertex $t$ adjacent in $H$ to an active $x$ misses $z$, the edge $xt$ lies in a base triangle $xyt$, where $y$ must be active. Choose a maximum matching at $x$ in $H$ covering $t$. Its partner is active. Apply Lemmas 2 and 3. $\square$

## 3. A minimal exchange on the active vertices

At every active vertex $x$, every maximum matching in its base link covers every neighbor in $H$. If $u$ were unmatched, add $xuz$ to the matching triangles and pay $xz,uz$ in addition to the matching and the minimum vertex cover payments. This gives a reduction to $G-x-M-uz$ costing exactly twice the packing gain. Moreover the base link has no vertex of degree one. Its sole incident edge would lie in every maximum matching. Deleting a maximum matching $M$ from the base link would lower its matching number. Using $M$, $xz$ and the edges to a minimum cover of the remaining link would then cost at most $2|M|$, again a contradiction.

Consequently an instance of (1) from Lemma 2 can be taken with all spokes of surviving vertices of $U$ in $R$ and at least one base triangle at $y$ in $R+yt$. Indeed an active vertex $x$ exists and has a base neighbor, since $xz$ lies in at least two triangles. Its base link contains an edge, and every edge $yt$ in the matching at $x$ with active endpoint $y$ participates in at least two base triangles, by the degree assertion applied at $y$. A second triangle persists in $R+yt$ since the matching removes no other edge at $y$ or $t$.

Among instances of (1) with all surviving spokes from $U$ present and at least one base triangle at $y$ in $R+yt$, minimize the number of vertices of $R$. Put $k=\nu(R)$. Write $T_y$ for the base link at $y$ in $R$ and $T_y^+$ for the corresponding link in $R+yt$. The latter adds the single vertex $t$ and its incident edges to the former. Write $r,r^+$ for the matching numbers of these links.

**Endpoint argument.** Suppose $B,uv$ is a smaller instance of (1) with all surviving spokes from $U$ present and $u$ active. Minimality implies there is no base triangle at $u$ in $B+uv$. Hence restoring $uv$ creates only $uvz$, and no minimum cover of $B$ can contain $uz$ or $vz$. It follows that $u$ has no neighbor in $B-z$. Otherwise all triangles at $u$ in $B$ use $uz$, and there is at least one since $u$ is active and all its base neighbors belong to $U$. Pack one, pay $uz$ and its opposite edge and delete $u$ and that opposite edge. Tightness gives a minimum cover containing $uz$, a contradiction.

**Lemma 5.** We have $r^+=r+1$.

**Proof.** Suppose $r^+=r$. For any maximum matching $M$ of $T_y$, let $B=R-y-M$. Extend a cover of $B$ to $R+yt$ by paying $M$, $yz$ and the edges from $y$ to a minimum cover of $T_y^+$. Extend a packing to $R$ by the matching triangles. Hence

$$
2k+1=\tau(R+yt)\le\tau(B)+2r+1\le2k+1.
$$

So $B$ is tight with $\nu(B)=k-r$. As in Lemma 2, every $uv\in M$ gives (1) in $B$ at each active endpoint $u$, since $yuv$ in the packing can be replaced by $yuz$. There is an active endpoint on every edge of $M$. By the endpoint argument each such endpoint has no base neighbor in $B$.

Every vertex of $T_y$ must be matched by $M$. Otherwise let $w$ be an unmatched neighbor. Choose a maximum packing of the tight graph $B$ avoiding $wz$ by single-edge avoidance in Section 2. Append the matching triangles and $ywz$ in $R$. This gives $k+1$ triangles. Thus $T_y$ consists of the matching alone. Indeed any other edge would be incident with a matched active endpoint and would remain in $B$.

If $t$ has a neighbor $w$ in $T_y^+$, let $wu$ be its matching edge. Replace $ywu$ by $ywt$ in the extension into $R^\ast$ and also add $wuz$. To do this we need a maximum packing of $B$ avoiding $uz,wz,wt$. One of $u,w$ is active and lies in no triangle of $B$, so its spoke to $z$ is automatically free. Call the other endpoint $v$. No minimum cover of $B$ contains $vz$ by the endpoint argument. Thus deleting $vz,wt$ cannot lower the packing number. If it did, the smaller bound and tightness would force a decrease of two in the covering number, giving a minimum cover of $B$ containing both edges. This proves the required avoidance. The extra triangle contradicts $\nu(R^\ast)=k$.

If $t$ has no neighbor in $T_y^+$, the nontriviality requirement gives $r\ge1$. Paying $M$ and $yz$ suffices to extend a cover of $B$ to $R+yt$ at cost $r+1\le2r$, again a contradiction. $\square$

Let $W_y$ be the set of neighbors of $t$ in $T_y^+$ that can be left unmatched by some maximum matching in $T_y$. The set is nonempty by Lemma 5.

**Lemma 6.** The set $W_y$ has an inactive member. In particular $t$ is active.

**Proof.** First suppose $w\in W_y$ is active and choose a maximum matching $M$ of $T_y$ leaving $w$ unmatched. Repeat the transfer in Lemma 3 with $M^+=M\cup\lbrace wt\rbrace$. Its proof of the smaller instance (1) uses only the activity of $w$, the availability of its spoke to $z$, and maximal size of $M^+$. It gives $B=R-y-M-wt$ tight with packing number $k-r-1$. By the endpoint argument $w$ has no base neighbor in $B$. Since $M$ misses $w$, its only base neighbors in $R$ are $y,t$. These are nonadjacent in $R$. Thus the only triangles at $w$ in $R$ are $ywz$ and $wzt$.

Two such active members $w_1,w_2$ give a strict saving. Pack $yw_1z,w_2tz$, pay $yz,zt$ and delete both vertices and the two paid edges. This contradicts tightness. Thus if all members of $W_y$ are active there is exactly one, say $w$.

We use the following bipartite matching fact. A minimum vertex cover can contain every member of a chosen part matched in every maximum matching. Indeed, start alternating paths at unmatched vertices on that side, following nonmatching edges outward and matching edges back. Each reached vertex on the chosen side can be left unmatched by toggling a path. The unreached vertices on that side and reached vertices on the other side cover all edges with one endpoint of every matching edge and no unmatched vertices.

Use a bipartition of $T_y^+$ with $t$ on the second side. In $T_y$ take a minimum vertex cover containing every first-side vertex matched in every maximum matching. This includes all neighbors of $t$ in $T_y^+$ except $w$. Use the matching $M$ from above. Pack its triangles and $ywz$, delete $y,w$ and $M$, and pay $M$, the edges from $y$ to this cover, $yz$ and $wt$. This covers even $R+yt$. The only added base triangle that may miss the chosen cover is $ywt$, hit by $wt$. The cost $2r+2$ for $r+1$ triangles contradicts (1).

There is therefore an inactive $w\in W_y$. The triangle $ywt$ in $H$ makes $t$ active. $\square$

## 4. Comparing the two links

Let $L$ be the set of common base neighbors of $y$ and $t$ in $R$. It is precisely the set of neighbors of $t$ in $T_y^+$. Define $T_t,T_t^+,W_t$ by exchanging $y,t$ in the definitions for $y$, and let $s$ be the matching number of $T_t$. Both augmented links are bipartite by Lemma 6. In each of the original links we can choose a bipartition with all vertices of $L$ on the same side, by restricting a bipartition of the augmented link.

The links $T_y,T_t$ cannot have a common edge, since its two endpoints with $y,t$ would give a four-clique in $H$ containing an active vertex. Also the centers $y,t$ are nonadjacent in $R$. Hence a matching packed at one center uses no edge of any matching packed at the other center, even when the matchings have common vertices.

The following two lemmas complete the proof. When the links have no common exposable neighbor we switch a single matched edge to force the forbidden instance of Lemma 3. When there is a common exposable neighbor we pack the restored triangle through it. This allows the endpoint argument to apply at the other center.

**Lemma 7.** We have $W_y\cap W_t\ne\varnothing$.

**Proof.** Suppose the sets are disjoint. Take an inactive $w\in W_y$ and a maximum matching $M$ of $T_y$ missing $w$. Every maximum matching of $T_t$ covers $w$. Choose one and denote its edge at $w$ by $uw$, with $u$ necessarily active. Removing $uw$ leaves a maximum matching $N$ of $T_t-w$, of size $s-1$.

Every $v\in W_y$ other than $w$ is matched in every maximum matching of $T_t-w$. Indeed both $v,w$ are matched in every maximum matching of $T_t$. A matching of size $s-1$ missing both in $T_t$ can be augmented to size $s$ by a single augmenting path. Its two endpoints are in opposite parts, so at least one of $v,w$ would remain unmatched.

Choose minimum vertex covers $K_y,K_t$ of $T_y,T_t-w$ respectively, each containing all vertices on the side of $L$ matched in every maximum matching of the corresponding graph, as in Lemma 6. Every $v\in L$ other than $w$ is in at least one of these covers. Those outside $W_y$ are in $K_y$ and the others are in $K_t$.

Put

$$
D=R-\lbrace y,t\rbrace -M-N,\qquad p=r+s+1.
$$

The edge $uw$ remains in $D$, since it belongs to $T_t$ and hence cannot belong to $T_y$. We compare two extensions, each of size $p$.

- In $R$, use $M$ at $y$ and $N$ at $t$, then $ywz$ and $twu$. The only edges required in $D$ are $zw,uw$.
- In $R^\ast$, use the same two matchings, then $ytw$ and $tuz$. The only edge required in $D$ is $zu$.

These extensions work since $M$ misses $w$ and $N$ misses both $u,w$. Therefore

$$
\nu(D-zw-uw)\le k-p,\qquad \nu(D-zu)\le k-p.
$$

Extend a cover of $D-zw$ to $R+yt$ by paying $M,N$, the edges from the two centers to $K_y,K_t$ respectively, and $yz,zt,wt,zw$. The edge $wt$ pays for the omission of $w$ from the second link and for the restored triangle $ytw$. Each other restored base triangle $ytv$ meets a payment to $K_y$ or $K_t$. This costs $2(r+s-1)+4=2p$. We conclude that

$$
\tau(D-zw)\ge2(k-p)+1.
$$

Set $B=D-zw-uw$. Then $2(k-p)\le\tau(B)\le2\nu(B)\le2(k-p)$, so $B$ is tight. Restoring $uw$ raises the cover number by one. Also $B+uw-uz$ is a subgraph of $D-zu$, so its packing number is at most $k-p$, and at least this large by its covering number. This gives (1) for $B,uw$. All surviving active vertices retain their spokes to $z$, while $w$ is inactive and misses $z$. This contradicts Lemma 3. $\square$

**Lemma 8.** We have $W_y\cap W_t=\varnothing$.

**Proof.** Suppose $w$ belongs to both sets. Choose maximum matchings $M,N$ in $T_y,T_t$ respectively, both leaving $w$ unmatched. Again put

$$
D=R-\lbrace y,t\rbrace -M-N,\qquad p=r+s+1.
$$

In $R^\ast$ use both matchings at their respective centers, then $ytw$. All $p$ triangles use no edges of $D$. In $R+yt$ pay $M,N$, the edges from the centers to minimum vertex covers of $T_y,T_t$, and $yz,zt,yt$. Thus

$$
2k+1=\tau(R+yt)\le\tau(D)+2p+1\le2\nu(D)+2p+1\le2k+1.
$$

Consequently $D$ is tight with packing number $k-p$.

For each $uv\in N$ with active endpoint $u$, restoring $uv$ raises the cover number of $D$ by one. Indeed all triangles at the two centers are paid independently of $M,N$, so we can omit the payment $uv$ when starting from a cover of $D+uv$. In the packing into $R^\ast$, replace $tuv$ by $tuz$. This still allows $ytw$ because $u\ne w$. Thus $\nu(D+uv-uz)\le k-p$, with equality by the cover number. This proves (1) for $D,uv$. The endpoint argument in Section 3 shows that $u$ has no base neighbor in $D$ and no minimum cover of $D$ contains $vz$.

We claim that $w$ is isolated in $T_t$. If $w$ is active, its only base neighbors in $R$ are $y,t$ by Lemma 6, and $yt$ is absent. If $w$ is inactive, any neighbor $v$ in $T_t$ is active. It must be matched by $N$ or we could add $wv$. But then $v$ has no base neighbor in $D$, while $wv$ remains there since $N$ misses $w$ and $M$ contains no edge of $T_t$. This proves the claim.

Now every maximum matching $N$ of $T_t$ misses $w$. Keep $M$ fixed and apply the argument above to each choice of $N$. Every active vertex of positive degree in $T_t$ has degree one. Indeed it can be matched by a maximum matching, and a second incident edge would remain in $D$. Every edge of $T_t$ has at least one active endpoint. Thus any component with more than one edge is a star with inactive center.

Suppose such a star has center $v$ and leaves $u,a$, with $uv\in N$. Replace $uv$ by $av$ to obtain another maximum matching $N'$. In the corresponding $D'$ the active endpoint $a$ has no base neighbor. Hence in $D$ its only base neighbor is $v$, since $D'$ differs by restoring $uv$ and deleting $av$. The only triangle at $a$ in $D$ is $avz$. Pack it, pay $az,vz$ and delete $a$ and $vz$. Tightness yields a minimum cover of $D$ containing $vz$, contrary to the endpoint argument for $uv$.

It follows that $T_t$ consists of the matching $N$ and isolated vertices. If $s>0$, the cover extension at the start of this proof can omit all $s$ edges from $t$ to the minimum vertex cover of $T_t$. The matching payments already cover every base triangle at $t$ in $R$ and $yt$ covers all restored triangles. This contradicts equality, so $s=0$.

If $t$ had a base neighbor $u\ne w$ in $R$, a maximum packing of the tight graph $D$ avoiding $zu$ could be extended into $R^\ast$ using $M$ at $y$, $ytw$ and $tuz$. This gives $k+1$ triangles. Thus $w$ is the only base neighbor of $t$ in $R$. Extend a minimum cover of $D$ to $R+yt$ by paying $M$, the edges from $y$ to a minimum cover of $T_y$, and $yz,wt$. Indeed the triangles involving $t$ are $twz,tyz,tyw$, all covered by these last two edges. The additional cost is $2r+2=2p$, contradicting $\tau(R+yt)=2k+1$. $\square$

Lemmas 7 and 8 contradict each other. This proves Theorem 1.

## 5. Iterating the local condition

**Corollary 9.** Suppose we can delete all vertices in nonempty groups as follows. At each step, in the remaining graph $J$, choose a group $A$ and optionally one exceptional vertex $z$ outside the group. In $J-z$ every vertex of $A$ must have bipartite link and no triangle may meet $A$ just once. Without an exception, impose these conditions on $J$. Delete only $A$ and repeat. The exceptional vertex can change from one step to the next. Then $\tau(G)\le 2\nu(G)$.

**Proof.** Otherwise take a first failure contained in $G$ and consider the first group meeting its vertices. All vertices of this first failure are still present. If the exception is in the first failure, the intersection with this group contradicts Theorem 1, since both hypotheses pass to subgraphs with the group restricted. Otherwise any member of the intersection has a bipartite link in the first failure itself, so the matching reduction at the start of Lemma 2 applies without any extra payment. $\square$

**Recognizing the class.** We can find such a sequence in polynomial time. Try each exception and also no exception. Mark as in Theorem 1 on the corresponding graph. The unmarked vertices form the largest admissible group for that choice, by the equivalence following Theorem 1. Remove any nonempty group found and start again. A choice cannot spoil an existing sequence. Restrict its groups to the surviving vertices and omit empty groups. The link and triangle conditions persist at each step. If a designated exception disappeared, those same conditions now hold without an exception. There are at most as many steps as vertices. Testing bipartiteness and scanning triangles until no mark changes both take polynomial time.

**Corollary 10.** If deleting one vertex leaves a graph in which each triangle has at least two vertices of bipartite link, then $\tau(G)\le2\nu(G)$.

**Proof.** With the deleted vertex as exception, take the vertices with bipartite link as the first group, if nonempty. The remaining graph minus the exception is triangle-free, so all its vertices can go next. Delete the exception last. $\square$

This includes the [independent transversal](protected.md) and [all links bipartite](odd-wheel.md) cases. For the first, outside the independent transversal each link is bipartite between transversal vertices and the remaining neighbors, since deleting the transversal destroys all triangles.

**Why the distinction matters.** Take three disjoint wheels with rims of length five. Join their three centers pairwise. Replace each vertex by $m\ge2$ independent copies and each edge by all edges between its two sets of copies. Call this graph $H$ and add a universal vertex $z$. In $H$ each rim vertex has a complete bipartite link between the copies of its center and the copies of the two neighboring rim vertices. A triangle involving the rim has two rim vertices. Corollary 9 deletes all rim vertices in the first group, then the three sets of centers with complete bipartite links, always leaving $z$ until last.

In contrast, each center has an odd cycle in its link in $H$, and there is a triangle of centers. Choosing a different exceptional vertex leaves a four-clique through $z$ and three other center copies. Thus no choice of exception works for Corollary 10. This example separates the hypotheses, without asserting that the bound on this example requires the new argument.

The unrestricted problem remains open. The proof needs a second active vertex on every base triangle that meets $A$. When the marking process reaches all vertices, a triangle with only one active vertex may prevent the switch in Lemma 7.

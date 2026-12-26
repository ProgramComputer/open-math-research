# Marking the common neighbors after deleting two vertices

[Independently reviewed](after-review.md) partial theorem for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). Use [the marking argument](marking.md), including the first-failure reductions, and its terminology. All graphs are finite and simple. No formal verification or priority claim.

**Theorem 1.** Suppose $G$ is a subgraph-minimal counterexample to Tuza's inequality $\tau(G)\le 2\nu(G)$. Here $\tau$ counts edges in a minimum triangle cover and $\nu$ counts triangles in a maximum edge-disjoint packing. Take any distinct $x,z$ for which $x$ has bipartite link in $G-z$. Then $xz$ is an edge. Put $H=G-\lbrace x,z\rbrace$. Starting from all centers of odd wheels of $H$, repeatedly mark the third vertex of a triangle of $H$ with two marked vertices. Every common neighbor of $x,z$ in $G$ must be marked.

The important change is the timing. The link of a common neighbor only needs to become bipartite **after** deleting $x$. We prove that this is enough whenever that neighbor survives the marking process unmarked. The main obstacle is the absence of some edges to $z$, called spokes. We remove vertices missing their spokes only after producing a pair of tight graphs. Equality in both graphs then controls how a matching can change.

## 1. Rooting the exchange

Assume otherwise. A bipartite link in $G$ would allow the ordinary matching reduction, so $xz$ is present. Write $A$ for the unmarked set in $H$ and call its vertices active. Other vertices of $H$ are inactive. Keep these designations in all subgraphs. A base neighbor means any neighbor other than $z$. Each active link in $H$ is bipartite and every triangle of $H$ meeting $A$ has at least two active vertices. There is no four-clique in $H$ containing an active vertex. A triangle avoiding $z$ is a base triangle. A vertex with a spoke is a neighbor of $z$ in the graph currently considered.

Call a graph tight if its covering number is twice its packing number. In any tight proper subgraph, deleting one edge preserves the packing number. More generally a pair of edges can be avoided simultaneously by a maximum packing if no minimum cover contains both. Indeed a loss in packing would force a cover saving of two by the smaller bound. We use the matching reduction and its equality consequences throughout. To recall the count, for a vertex with bipartite link and a maximum matching of size $h$ in that link, delete the vertex and the matching edges. Append the $h$ triangles at the vertex. Pay for the matching edges and the edges to a minimum vertex cover of the link, at cost $2h$ by König's theorem. In a tight proper subgraph the remainder must be tight and its packing number drops by exactly $h$.

An exchange consists of $R$ and a missing edge $yt$ of $R$ present in $H$, where $R+yt\subseteq G-x$, $y$ is active and $yz$ is present. Write $R^\ast=R+yt-yz$. The three conditions are

$$
\tau(R)=2\nu(R),\qquad
\tau(R+yt)=2\nu(R)+1,\qquad
\nu(R^\ast)=\nu(R). \tag{1}
$$

They imply $R^\ast$ is tight. We impose **no** other spoke condition here.

**Lemma 2.** There is an exchange such that either $tz$ is absent or $y$ has a base neighbor in $R$ with a spoke.

**Proof.** Choose an unmarked common neighbor $y$ of $x,z$. Take a maximum matching $M$ in the bipartite link of $x$ in $G-z$. It must cover $y$. Otherwise we can append the additional triangle $xyz$ and pay $xz,yz$ beyond the matching payments, reducing to $G-x-M-yz$ at exact cost twice the gain. Moreover the link after removal of $M$ still has the same matching number. Otherwise pay $M$, $xz$ and the edges from $x$ to a minimum vertex cover of this smaller link, at cost at most $2|M|$, again contradicting failure. Thus there are two edge-disjoint maximum matchings, both covering $y$.

If either partner of $y$ misses $z$, choose that matching. Otherwise choose either and note that the other partner has a spoke. Write $yt$ for the selected edge and $R=G-x-M$. The edge to the other partner remains. Paying $M$, the edges to a minimum link cover and $xz$ costs $2|M|+1$. The tightness and restoration argument of [marking Lemma 2](marking.md) gives (1). It only needs the spoke $yz$ for the switch from $xyt$ to $xyz$, with no requirement on the other neighbors. In detail,

$$
2\nu(G)+1\le\tau(G)\le\tau(R)+2|M|+1\le2\nu(R)+2|M|+1\le2\nu(G)+1.
$$

If restoring $yt$ costs nothing, omit its payment. To see the packing condition, any packing in $R^\ast$ extends by the matching triangles with $xyz$ replacing $xyt$. $\square$

## 2. Removing missing spokes

**Lemma 3.** There exists an exchange such that every surviving active vertex other than possibly $t$ has a spoke, and $R+yt$ has a base triangle through $y$.

**Proof.** Start with Lemma 2. Suppose an active $w\ne t$ has no spoke. Its full link in $R$ is bipartite. The link in $R+yt$ differs by at most the edge $yt$. Its matching number cannot increase. Otherwise removing $yt$ from a maximum matching of the enlarged link gives a maximum matching $M$ of the old link missing $y,t$. The exact reduction in $R$ gives $B=R-w-M$ tight with packing number $\nu(R)-|M|$. Choose a maximum packing of $B$ avoiding $yz$. The matching triangles and $wyt$ then extend it into $R^\ast$, violating (1).

Choose a maximum matching $M$ in the old link. If we are preserving an edge from $y$ to a base neighbor with a spoke, take $M$ avoiding this edge. This is possible because removal of any maximum matching leaves the matching number unchanged. A decrease would give a saving of one in the exact reduction in $R$, by covering the remaining link after paying for the matching.

Once more $B=R-w-M$ is tight. Extend a cover of $B+yt$ by the matching and the edges from $w$ to a minimum cover of the enlarged link. This costs only $2|M|$, so $\tau(B+yt)=\tau(B)+1$. A packing in $B+yt-yz$ extends by the matching triangles to $R^\ast$, so its maximum size equals $\nu(B)$ by (1) and the cover bound. Thus we retain an exchange with the alternative of Lemma 2 unchanged.

Repeat until no such $w$ remains. If $tz$ is absent, restoring $yt$ must create a base triangle. If $tz$ is present and $R+yt$ has no base triangle at $y$, restoration creates only $ytz$. Yet $y$ has a base neighbor $u$ with a spoke. Pack $yuz$, pay $yz,uz$ and delete $y$ and $uz$. This exact reduction in $R$ gives a minimum cover containing $yz$, already covering $ytz$. That contradicts (1). $\square$

Minimize the vertex count among exchanges satisfying Lemma 3. Put $k=\nu(R)$. Let $T_y$ be the base link at $y$ in $R$, $T_y^+$ its enlargement in $R+yt$, and $r$ the matching number of $T_y$. Use the analogous definitions at $t$ with matching number $s$. Write $L$ for the common base neighbors of $y,t$ in $R$, and $W_y,W_t$ for the vertices in $L$ that can be left unmatched by maximum matchings in the respective original links.

**Endpoint observation.** If a smaller exchange $B,uv$ starts at an active $u$ and every surviving active vertex except possibly $v$ has a spoke, then $B+uv$ has no base triangle through $u$. Thus restoring $uv$ creates just $uvz$, both spokes exist, and no minimum cover of $B$ contains either spoke. In fact $u$ belongs to no triangle of $B$. Otherwise use the exact reduction at the end of Lemma 3.

## 3. Two links and the exceptional missing spoke

Whenever $t$ is active the two enlarged links are bipartite. They can be partitioned so that all of $L$ is on one side in each. Edges of $T_y$ and $T_t$ cannot coincide because a common edge would give a four-clique with $yt$ in $H$. Thus maximum matchings $M,N$ at $y,t$ can be packed simultaneously in $R$. Denote the remainder by $D=R-\lbrace y,t\rbrace -M-N$.

We use the bipartite matching fact of marking Lemma 6. A minimum vertex cover can include all members of one designated part that are matched in every maximum matching. This follows by starting alternating paths at all exposed vertices in that part. Thus we can take minimum covers $K_y,K_t$ of $T_y,T_t$ containing $L\setminus W_y,L\setminus W_t$ respectively. We call paying the edges from a center to its chosen cover paying for the cover.

**Lemma 4.** All surviving active vertices have spokes.

**Proof.** Only the case of an active $t$ without a spoke needs attention. If $w\in W_y\cap W_t$, take both matchings missing $w$. In $R^\ast$ append $ytw$ as well. Pay $M,N$, both covers and $yt$ to extend a cover of $D$ to $R^\ast$. There are no spokes at the centers in $R^\ast$. Thus the cost is $2(r+s)+1$ for $r+s+1$ triangles, contradicting tightness.

Now $W_y,W_t$ are disjoint, so the two covers already handle every restored base triangle through $yt$. Pay $M,N$, both covers and $yz$ to extend to $R+yt$. The additional cost is $2(r+s)+1$. Appending both matchings in $R$ forces $D$ tight with $\nu(D)=k-r-s$. This applies to every pair of maximum matchings. For each $uv\in M$ with $u$ active, omit the payment $uv$ when starting with a cover of $D+uv$. The increase of one is necessary. Switching $yuv$ to $yuz$ in the extension to $R$ gives (1) for $D,uv$. All remaining active vertices have spokes, so the endpoint observation applies.

Every vertex of $T_y$ with a spoke is matched in every maximum matching. Otherwise append a triangle through $yz$ in $R$, using a maximum packing of $D$ avoiding the other spoke. Every nonisolated vertex of $T_y$ has a spoke since it is matched in some maximum matching and each matched edge has an active endpoint. For the matching assertion, if a maximum matching misses a nonisolated vertex, replace a matching edge at one of its neighbors by the edge to that vertex. Hence $T_y$ is a matching plus isolates. Indeed any additional edge between matched vertices has an active endpoint and both spokes, and remains in $D$, contradicting the endpoint observation.

If $v\in W_t$, it is matched in $M$, say to $u$. Choose $N$ missing $v$. Use a maximum packing of $D$ avoiding both $uz,vz$. One of the two belongs to no triangle by the endpoint observation and we can avoid the other by tightness. Replace $yvu$ by $ytv$ and $uvz$ in the extension into $R^\ast$. This gives $k+1$ triangles. Therefore $W_t$ is empty. Now $K_t$ handles every restored triangle and $M$ covers all the old base triangles at $y$. The extension to $R+yt$ can omit the payment for $K_y$, so $r=0$.

With $r=0$ there is no base triangle at $y$ in $R$ and $y$ has no neighbor in $T_y$ with a spoke. Thus $y$ lies in no triangle of $R$. By nontriviality there is a restored triangle $ytw$. Append it to a maximum packing of $R$ avoiding $tw$. This gives $k+1$ triangles in $R^\ast$, a contradiction. $\square$

## 4. Getting a second active center

**Lemma 5.** The matching number of $T_y^+$ is $r+1$.

**Proof.** Suppose it is $r$. For any maximum matching $M$ in $T_y$ take $B=R-y-M$. Extend a cover of $B$ to $R+yt$ by paying $M$, $yz$ and the edges from $y$ to a minimum cover of $T_y^+$. The cost is $2r+1$. Extend a packing to $R$ by the matching triangles. Thus $B$ is tight with packing number $k-r$, and restoring any $uv\in M$ raises the covering number by one. Switching to $yuz$ gives an exchange at each active endpoint $u$. Apply the endpoint observation.

As in Lemma 4, every vertex of $T_y$ with a spoke is always matched, every nonisolated vertex has a spoke, and $T_y$ consists of the matching and isolated vertices. If $w\in L$, it is matched or the rank increases. Write $wu$ for the matching edge. Replace $ywu$ by $ywt,wuz$ in the extension into $R^\ast$. This needs a maximum packing of $B$ avoiding $wz,uz,wt$. One of the spokes belongs to no triangle by the endpoint observation. No minimum cover contains the other, so it can be avoided together with $wt$. The extra triangle is impossible. Thus $L$ is empty. Nontriviality gives $r>0$. Paying $M$ and $yz$ now suffices to extend to $R+yt$, a contradiction. $\square$

**Lemma 6.** Some $w\in W_y$ is inactive. Hence $t$ is active.

**Proof.** $W_y$ is nonempty by Lemma 5. For an active $w\in W_y$ choose $M$ missing $w$. In $R^\ast$ reduce exactly at $y$ by $M$ together with $wt$. The remainder $B=R-y-M-wt$ is tight with $\nu(B)=k-r-1$. Restoring $wt$ raises the cover number by one. Switching $ywt$ to $ywz$ in the extension to $R$ gives an exchange at $w$. The endpoint observation shows that $tz$ exists, $w$ belongs to no triangle of $B$, and no minimum cover of $B$ contains $tz$.

There is no base triangle at $w$ in $R-y$. Indeed none survives in $B+wt$ and a triangle removed by an edge of $M$ would give a four-clique with $y$ in $H$. Suppose $ywc$ is a base triangle of $R$. Then $c$ misses $z$ since $wc$ survives in $B$. Thus $c$ is inactive. It is matched to some active $v$ in $M$ since $w$ is exposed. In the extension into $R$ replace $yvc,ywz$ by $ywc,yvz,wtz$. The exterior edges needed in $B$ are $wc,vz,tz$. The first belongs to no triangle and the other two can be avoided simultaneously. This gives $k+1$ triangles.

Consequently the only triangles through $w$ in $R$ are $ywz,wtz$. As in marking Lemma 6, two such active members of $W_y$ permit packing one triangle of each kind and paying only $yz,tz$, contradicting tightness after deleting both vertices and the two paid edges. If there is just one member of $W_y$ and it is active, pack the matching triangles and $ywz$. Delete $y,w,M$ and pay $M$, the cover $K_y$, $yz$ and $wt$. The last payment hits both $wtz$ and the only restored base triangle possibly missed by $K_y$. This covers $R+yt$ at cost $2(r+1)$ for $r+1$ added triangles in $R$, contradicting (1). Therefore $W_y$ has an inactive member, and the second active vertex in $ywt$ must be $t$. $\square$

## 5. The two-center contradiction

Both centers are now active. Use the notation of Section 3.

**Lemma 7.** $W_y\cap W_t$ is nonempty.

**Proof.** Suppose otherwise. Take an inactive $w\in W_y$ and a maximum matching $M$ in $T_y$ missing $w$. Every maximum matching in $T_t$ covers $w$, say by $uw$ with $u$ active. Delete this edge from such a matching to get a maximum matching $N'$ of $T_t-w$, of size $s-1$. Choose the minimum cover $K_t'$ of this smaller link to include all mandatory vertices on the side of $L$. It includes all of $W_y$ except $w$. In fact any maximum matching there missing another such vertex could be augmented to size $s$ in $T_t$ by one augmenting path. The two exposed vertices on the same side cannot both become matched, contradicting their mandatory status in $T_t$.

Let $D'=R-\lbrace y,t\rbrace -M-N'$ and $p=r+s+1$. In $R^\ast$ append both matchings and $ytw,tuz$. Only $uz$ is required in $D'$, so $\nu(D'-uz)\le k-p$. In $R+yt$ pay $M,N'$, both covers $K_y,K_t'$, and $yz,tz,tw$. These payments hit every triangle at either center. In particular $tw$ handles the omitted vertex in $T_t$ and the triangle $ytw$. Every other restored base triangle is covered by $K_y$ or $K_t'$ via its edge from the corresponding center. Start from a cover of $D'$ retaining $zw$ if present. The added cost is $2r+2(s-1)+3=2p-1$. Now

$$
2(k-p)+2\le\tau(D')\le\tau(D'-uz)+1\le2\nu(D'-uz)+1\le2(k-p)+1,
$$

a contradiction. $\square$

**Lemma 8.** $W_y\cap W_t$ is empty.

**Proof.** Fix $w$ in the intersection. Choose both maximum matchings to miss $w$, and keep $M$ fixed. Append the two matchings and $ytw$ in $R^\ast$. Pay $M,N$, the two covers and $yz,tz,yt$ in $R+yt$. This is $2p+1$ payments for $p=r+s+1$ triangles. Therefore $D$ is tight with $\nu(D)=k-p$. By omitting a matching payment and switching $tuv$ to $tuz$ as in marking Lemma 8, every active endpoint $u$ of $uv\in N$ gives an exchange in $D$. Both spokes exist, $u$ belongs to no triangle of $D$, and no minimum cover of $D$ contains $vz$.

**First consider the graph $T_t-w$.** Every maximum matching there has size $s$ and the preceding argument applies to every one of them. Every nonisolated vertex has a spoke since it belongs to some maximum matching. Every active vertex of positive degree has degree one, since a second incident edge would remain in $D$ with both spokes. Thus every component with more than one edge is a star with inactive center. Suppose such a star has center $v$ and leaves $u,a$, with $uv$ in $N$. Switch to $av$ in another maximum matching. In its remainder the active vertex $a$ lies in no triangle. Hence every triangle at $a$ in $D$ uses $av$. A base triangle $avb$ would require $b$ active since $v$ is inactive. Then $abz$ would persist in the switched remainder. Thus the only triangle at $a$ in $D$ is $avz$. Pack it, pay $az,vz$ and delete $a$ and $vz$. Tightness gives a minimum cover containing $vz$, impossible. This proves that $T_t-w$ consists of the matching $N$ and isolates.

**Now restore $w$ in the link.** If $w$ is active, it is isolated in $T_t$ by the proof of Lemma 6. Otherwise every neighbor $v$ there is active and matched in $N$ by maximality. The edge $wv$ persists in $D$ since the link edge sets are disjoint. If $w$ has a spoke, this violates the exclusion of triangles at $v$ in $D$. Thus any member of the intersection with a spoke is isolated in $T_t$.

If $s>0$, no member of the intersection can be isolated in $T_t$. Indeed choosing that member as $w$ lets us omit the cost of $K_t$ because $N$ covers all old triangles at $t$ away from $z$, and $yt$ covers all restored ones. Hence $w$ misses $z$. Paying just $tw$ instead of $K_t$ also suffices since every edge of $T_t$ outside $N$ is incident with $w$. This forces $s=1$. Now $T_t$ consists of one edge $uv$ in $N$, the edge $wv$ and isolated vertices. There cannot be edges from $w$ to both ends of $uv$ by bipartiteness.

The only mandatory vertex of $T_t$ is $v$, which is not in $L$ since $v,w$ would then give a four-clique with $y,t$. Hence $L\subseteq W_t$. There is no second member of $W_y\cap W_t$. It would have to be nonisolated and lack a spoke, while $u,v$ have spokes. Therefore $K_y$ covers $L$ except for $w$. Pay $tw$ in place of $K_t$ and omit $yt$. All restored triangles are hit, including $ytz$ by $yz$, contradicting equality.

Finally let $s=0$. If $t$ has a base neighbor $b\ne w$ with a spoke, append both $ytw,tbz$ and the matching at $y$ to a maximum packing of $D$ avoiding $bz$. This gives $k+1$ triangles in $R^\ast$. Thus $w$ is the only possible base neighbor of $t$ with a spoke. When there is none, pay $M,K_y,yz,yt$ to extend a cover of $D$ to $R+yt$. When $w$ has a spoke, it is the only member of the intersection by the same packing argument with any other choice of exposed vertex. Since $L=W_t$, the payment for $K_y$ covers $L$ except for $w$. Use $tw$ in place of $yt$ in this case. Both extensions cost $2r+2=2p$, contradicting (1). $\square$

Lemmas 7 and 8 complete the proof of Theorem 1.

## 6. A graph class and a separating example

**Corollary 9.** Suppose $G$ contains distinct vertices $x,z$ such that the link of $x$ in $G-z$ is bipartite and all links in $G-\lbrace x,z\rbrace$ are bipartite. Then $\tau(G)\le2\nu(G)$.

**Proof.** Take a first failure inside $G$ if possible. If it omits $x$, use the all-links case of [the earlier theorem](odd-wheel.md), or the bipartite link reduction if $z$ is absent as well. If it retains $x$ and omits $z$, the link at $x$ suffices. Otherwise both hypotheses pass to this failure. The edge $xz$ is present and has a common neighbor, since every edge lies in at least two triangles. But the marking starts empty, contrary to Theorem 1. $\square$

For example, start with a four-cycle on vertices $u_i$ with subscripts modulo four. For each $i$ add an edge $a_i b_i$, join $u_i$ to both ends, and join $u_{i-1}$ to $a_i$ and $u_{i+1}$ to $b_i$. Use no other edges. Replace each vertex by $m\ge2$ independent copies with all edges between copies of adjacent vertices. Join $x$ to all the cycle copies and no other vertices, then add a universal $z$.

Before making copies, the link at $u_i$ is the path from $u_{i-1}$ through $a_i,b_i$ to $u_{i+1}$ with one extra leaf at each end. Each new vertex has a path on three vertices as link. Replacement preserves bipartiteness of these links. The link at $x$ after deletion of $z$ is also bipartite, so the corollary applies.

Nevertheless, in $G-z$ every cycle copy is an odd-wheel center. Its link contains the five-cycle obtained by closing the indicated path through $x$. These initial marks force every other vertex, including $x$, using two consecutive cycle classes. If any other vertex is deleted, every surviving vertex other than $z$ still lies in a triangle disjoint from $z$ by the multiplicity of the classes. Thus all remaining vertices are centers of wheels of rim length three. Hence the earlier [group deletion criterion](marking.md) cannot start. Also $G-z$ needs at least four colors by the odd wheel, so $G$ requires at least five.

This leaves open the unrestricted case. The proof uses one initial bipartite link after an exceptional deletion, and the marking condition after deleting two vertices need not fail in general.

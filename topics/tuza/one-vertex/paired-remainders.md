# The remainder after the two perfect matchings

Extension of the [simultaneous matching theorem](simultaneous.md) for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No claim of priority or formal verification.

## 1. One unit of deficit

Keep $G,x,z,L,H,T$ as in Theorem 1 of the simultaneous matching proof. Thus $G$ is a first failure of Ruilin Shi's joint assertion. The adjacent centers $x,z$ have bipartite reduced links $L,H$, respectively, and their common neighborhood is $T$. Choose **any** edge-disjoint perfect matchings $M,N$ of $L,H$. Their existence is that theorem. Put

$$
P=M\cup N,\quad s=|P|,\quad R=G-x-z-P,\quad h=\nu(G)-s.
$$

A graph is near-tight if its edge cover number for triangles is exactly one less than twice its triangle packing number. Here and below all triangle packings are edge-disjoint.

**Theorem 1.** The graph $R$ is near-tight with $\nu(R)=h$. For every $t\in T$, put $tu\in M$, $tv\in N$. The graph $R+tu+tv$ is near-tight with packing number $h+1$.

The reason to expect a special structure is numerical. Pack $M$ at $x$ and $N$ at $z$ to see $\nu(R)\le h$. A cover of $R$ extends by $P$, the spokes to a bipartite side at each center and $xz$. Perfectness gives $s$ spokes, so $\tau(R)\ge2h-1$. By the joint assertion on proper subgraphs, $\nu(R)=h$ and either $R$ is near-tight or it is classified.

For any $t$, the two matched partners $u,v$ are distinct. Put $R_t=R+tu+tv$. Restoring these edges allows the switch to $xzt$, keeping all matching triangles except those at $tu,tv$. Thus $\nu(R_t)\le h+1$ and the cover cost drops by two, giving $\tau(R_t)\ge2h+1$. Equality in the joint assertion on $R_t$ is impossible. Otherwise $R_t$ is classified and can avoid its two incident edges $tu,tv$ in a maximum packing, as in the first part of [the paired link comparison](paired-links.md). This would give $\nu(R)\ge h+1$. Thus $R_t$ is near-tight of the stated rank.

We must exclude classification of $R$. We do this by examining the full link at a common neighbor $t$. Locally each surviving triangle component would give a three-vertex clique in that link. After the two matched edges at $t$ are restored, the matching endpoint condition at $t$ forces both partners to be common neighbors too. Following the matchings then forces an isolated even cycle in another link.

## 2. What classification would imply

Assume $R$ classified. We use [Shi's endpoint condition, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269). In a full link in $G$, a nonempty matching cannot have the edges touching its endpoints after subtracting the matching covered by at most as many vertices. We also use [the clique exposure observation](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2493-L2517). In a four-clique or five-clique in $G$ the edges on no triangle outside the clique form a matching.

Fix $t\in T$, with partners $u,v$ as above. Denote the full link of $t$ by $D$. The induced subgraph of $D$ outside $x,z,u,v$ equals the link of $t$ in $R$. In fact every matching edge away from $t$ has at most one endpoint adjacent to $t$, since two would give a triangle in $L$ or $H$. More generally the link of $t$ in $R_t$ is $D-x-z$.

**Lemma 2.** The components of $D-x-z-u-v$ are single vertices or three-cliques.

**Proof.** It suffices to exclude a five-clique component $Q$ of $R$ containing $t$. The clique has at most two vertices in each reduced link. Since $t$ belongs to both, at least two vertices of $Q$ lie outside $V(L)\cup V(H)$. Any edge between such vertices cannot gain an outside triangle on restoring the centers and $P$. Three such vertices are therefore impossible by the exposure observation.

If there are exactly two, say $a,b$, the other three consist of $t$ and one exclusive vertex of each link. Let $c$ be the exclusive vertex of $L$. As $ab$ has no outside triangle in $G$, both $ac,bc$ must have outside triangles. Each would need the unique matching edge at $c$, since $a,b$ see neither center and are on no matching edge. Its other endpoint lies outside $Q$ and would have to see both $a,b$ in $R$. This creates an outside triangle on $ab$ in $R$, a contradiction. $\square$

In each three-clique of Lemma 2, at most one vertex sees $x$, since two would give a triangle with $t$ in $L$. Similarly at most one sees $z$.

Call a common neighbor of $t,u$ in $R$ a tip for $tu$, and use the analogous convention for $tv$. These are exactly the vertices outside $x,z,u,v$ adjacent in $D$ to the corresponding partner.

**Lemma 3.** If both edges have tips then they have the same unique tip $w$. It sees neither $x$ nor $z$ and is isolated in $D-x-z-u-v$.

**Proof.** Tips $p$ for $tu$ and $q$ for $tv$ with $p\ne q$ would give edge-disjoint pages $tup,tvq$ in $R_t$. A maximum packing of the classified $R$ can avoid their four old edges. Indeed a page uses at most one edge of a clique component, since its base is absent. In a five-clique any two edges can be avoided by taking the complement of a four-cycle containing them. Only opposite edges in a four-clique could obstruct avoidance. These would have to be $up,vq$, since $tu,tv$ are both absent. But then $pq$ is in that clique, and $tpq$ puts $t$ in it too. This contradiction proves avoidance. Appending the two pages would exceed $h+1$ triangles.

Thus both edges have just the same tip $w$. It cannot see $x$ because $t,u,w$ would form a triangle in $L$. It misses $z$ similarly. If $tw$ were in a clique component of $R$, include it in a minimum cover of that component. If $uv$ is present, the triangle $uvw$ lies in another clique component of $R$ since $tu$ is absent. Include $uv$ in a minimum cover there. These choices give a minimum cover of $R$ meeting all new triangles of $R_t$, contrary to $\tau(R_t)>2h=\tau(R)$. Hence $tw$ is on no triangle of $R$, as required. $\square$

## 3. Applying the endpoint condition at a common neighbor

We will exhibit a matching and a cover of the link left after subtracting it. We first specify them on a small induced subgraph containing $x,z,u,v$ and all isolated vertices of Lemma 2. In each case the cover contains at least one center. All contacts of the remaining three-cliques with the small subgraph are then already covered except possibly those to the other center. Such a center sees at most one vertex in each three-clique. In that three-clique add this vertex to the cover and the edge opposite it to the matching. If there is no such vertex choose any one. This deals with each whole three-clique at equal cost. We spell out the contacts when a partner has further neighbors.

Two isolated vertices of Lemma 2 cannot have the same neighborhood of size two in $D$. If they did, match them to their two neighbors and use those neighbors as a cover of all edges touching the matched endpoints, contrary to Shi's condition. The same test applies to any two nonadjacent vertices of $D$ with the same two neighbors. Every vertex of $D$ has degree at least two by [Shi's Lemma 2.1](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L170-L212).

**Lemma 4.** The partners $u,v$ are both in $T$, they are nonadjacent, and both matched edges have the common unique tip of Lemma 3.

**Proof.** If $uv$ is present, then $u$ is exclusive to $L$ and $v$ to $H$, since otherwise $t,u,v$ give a triangle in one of the links.

Consider first $uv$ present. If one edge has no tip, say $tu$, then $u$ has just the neighbors $x,v$ in $D$. An isolated vertex of Lemma 2 sees only vertices among $x,z,v$. It cannot see $z,v$ together by bipartiteness of $H$ at $t$, and cannot have neighborhood $x,v$ by the two-neighbor test at $u$. Thus the only possible such vertex is one $q$ seeing $x,z$.

If both edges have tips instead, Lemma 3 gives just the vertex $w$ seeing $u,v$ and possibly one additional isolated $q$ seeing $x,z$. In either subcase take $x,v$ for the cover. If $q$ exists take $zq$ in the matching, and otherwise take $zv$. Add $uw$ if $w$ exists and $xu$ otherwise. These two matching edges leave all remaining edges of the small subgraph covered. All other contacts at the partners are at $v$, which is paid. Completing the matching on the three-cliques gives the forbidden endpoint condition.

Now suppose $uv$ is absent. If $tu$ has no tip, $u$ must see $z$ as well as $x$ by the degree condition in $D$. These are its only neighbors. Thus $tv$ must have a tip, since otherwise $v$ duplicates $u$.

Some tip $w$ for $tv$ has both $tw,vw$ on no triangle of $R$. Indeed each clique component of $R$ sees at most one edge over all two-edge paths between $t,v$. It misses at least one of $t,v$, and two neighbors of the missing endpoint would bring it into that same clique by a triangle. Thus if every path used a clique edge, suitable minimum covers in the cliques would meet all of them simultaneously. As there is no triangle on $tu$ in $R_t$, this would contradict $\tau(R_t)>\tau(R)$.

The vertex $w$ is isolated in $D-x-z-u-v$. It cannot see $z$ since $tv$ is in $H$, and it misses $u$. Thus its two neighbors in $D$ are $x,v$. As $w$ sees $x$, the partner $v$ cannot see $x$ by the bipartiteness of $L$. Any further isolated vertex could see only $x,z,v$, with $z,v$ forbidden together. This would duplicate $u$ or $w$. Now pay $x,v$ and match $zu,xw$. All additional partner contacts are again at the paid $v$. The three-cliques complete the contradiction.

It remains that $uv$ is absent and both matched edges have tips. These tips must be the single $w$ of Lemma 3. Any further isolated vertex sees just $x,z$, so there is at most one such $q$. Other than $w$, neither partner has a neighbor outside $x,z,u,v$.

* If $q$ exists take the matching $xq,zu,vw$ and cover $x,z,w$ when $u$ sees $z$. If only $v$ sees both centers, interchange the roles of the two centers and their partners first.
* If neither partner sees both centers, pay $x,v$ and match $uw$ and either $zq$ or, when $q$ is absent, $zv$.
* If just $u$ sees both centers and $q$ is absent, pay $z,w$ and match $xu,zv$. The same argument applies with the roles interchanged if just $v$ sees both centers.

Each choice completes by the three-clique rule above. The only possibility left has both partners in $T$, as claimed. $\square$

## 4. Following the common tips

By Lemma 4 every vertex of $T$ has both matching partners in $T$. Thus the edges of $P$ there give a union of alternating even cycles. Fix one such cycle. For each $t$ on it, the two incident edges have the same unique tip in $R$. This tip is independent of the endpoint from which an edge is viewed. Hence a single vertex $w$ is the tip for every edge of the cycle.

The edge $tw$ lies in no triangle of $R$ by Lemma 3. The vertex $w$ misses $x,z$, so it is not incident with any edge of $P$. Therefore the only triangles on $tw$ in $G$ are the two with the matching partners of $t$. This holds at every cycle vertex. In the full link at $w$ our even cycle is consequently a whole component. Taking one of its perfect matchings and one bipartite side of the cycle violates Shi's endpoint condition. This excludes classification of $R$ and proves Theorem 1. $\square$

In particular the two restored edges at each common vertex meet every maximum packing of the corresponding larger near-tight graph, and deleting them gives a smaller near-tight graph. The general case of such pairs is open.

## 5. No single triangle accounts for the deficit

The two bipartitions may fail to agree on $T$. This failure also supplies a useful lower bound. Fix arbitrary bipartitions of $L,H$ and label each $t\in T$ by its two side indices in $\lbrace0,1\rbrace$. **All four labels occur.** Otherwise the sides opposite the two coordinates of a missing label would be minimum covers meeting all of $T$ between them, contrary to the simultaneous matching theorem.

**Lemma 5.** For each $t\in T$ and for any minimum cover of $R$, there exist tips $p$ for $tu$ and $q$ for $tv$ with $p\ne q$ such that the four edges $tp,up,tq,vq$ all miss the cover.

**Proof.** Restoring both edges costs two additional payments by Theorem 1. Hence the given cover must miss some page $tup$ and some page $tvq$. Otherwise the other restored edge alone would suffice, covering also the possible triangle $tuv$. If the two missed pages cannot be chosen with distinct tips, then there is just one missed page at each edge, with a single common tip $w$. If $uv$ is present, $uvw$ already belongs to $R$ and the edges $uw,vw$ are unpaid. Thus $uv$ is paid. In all cases adding $tw$ alone would suffice, a contradiction. $\square$

**Theorem 6.** Deleting the three edges of any triangle belonging to a maximum packing of $R$ leaves an unclassified graph. In particular $R$ has no unavoidable edge.

**Proof.** Suppose $R-E(B)$ is classified for a triangle $B$ belonging to a maximum packing of $R$. Its packing number is $h-1$ since one can remove $B$ from this packing or append it to any packing of the remainder.

We first bound the labels $t$ that can use an edge of $B$ in either of the two pages of Lemma 5. Each of the two old edges of a page $tup$ has exactly one endpoint in $L$. This holds because $p$ sees both $t,u$ and so cannot be in $L$. The endpoint in $L$ is $t$ or its partner in $M$. The analogous rule holds for $H$ and $tvq$.

* A vertex of $B$ in neither link cannot provide such an endpoint. An exclusive vertex can provide at most one label, that of its matching partner in its own link if that partner belongs to $T$. Thus if $B$ misses $T$, the number of labels is at most three.
* A common vertex $a$ of $B$ can provide only its label and the complementary label. Indeed, any matching partner of $a$ in $T$ is adjacent to it in both bipartite links. If $B$ has two common vertices these are adjacent and give the same two labels. The third vertex is outside both links since the links are bipartite.
* Suppose just one vertex $a$ of $B$ is common. If at most one of the others is exclusive to a link, the bound is again three. Otherwise the other vertices $b,c$ must be exclusive to different links, say $L,H$ respectively. For $b$ to provide the endpoint in $L$ the edge of the page must be $bc$, since $ba$ has both ends in $L$. Its page is then $tbc$. But $t$ sees $b$ in $L$ and $c$ in $H$, just as $a$ does. Hence $t$ has the label of $a$. The argument for $c$ is identical.

Consequently at least one label cannot use $B$. Choose a common vertex $t$ with that label and pages with distinct tips by Lemma 5. Their four old edges lie in the classified graph $R-E(B)$. The avoidance argument of Lemma 3 applies there without change. In particular the opposite contacts $up,vq$ would force $t$ into their unit via $tpq$, since $tp,tq$ are still present. Thus we can append both pages and $B$ to $h-1$ packed triangles. This contradicts $\nu(R_t)=h+1$.

If an edge $g$ of $R$ were unavoidable, [Shi's near-tight one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414) would give a classified graph $R-g$ and a triangle through $g$ whose other edges lie on no triangle of $R-g$. This triangle extends every maximum packing of $R-g$ to a maximum packing of $R$. Deleting its three edges would still leave a classified graph. $\square$

This reduces the remaining issue to a near-tight residual with no unavoidable edge. The four old edges of any pair from Lemma 5 together meet every maximum packing there, yet miss the specified minimum cover. No contradiction for that remaining possibility is asserted.

# Missing spokes in the equality problem with two bipartite links per base triangle

Working proof toward [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. The comparison starts at deficit one as in [the equality proof](equality.md). No formal verification or priority claim.

## 1. Setting up a fixed target

Suppose $G-z=H$ has at least two vertices with bipartite links in $H$ on each triangle. Keep those vertices designated active through all subsequent restrictions. A base vertex or base triangle avoids $z$. Write $uz$ for the spoke of $u$. A vertex with its spoke present is positive and a vertex with its spoke absent is negative. A graph is classified if every triangle component is a four-clique. It is near-tight if $\tau=2\nu-1$.

The [marking theorem](marking.md) proves the inequality. Consider the additional assertion that equality requires classification. Assume a failure with the fewest edges, then the fewest vertices. Every proper subgraph satisfies the additional assertion, by heredity. As in Lemma 3 of the equality proof, every edge lies in at least two triangles, the graph is one triangle component and its minimum degree is at least four. Every edge in $H$ therefore lies in a base triangle. The inactive vertices are independent. Every four-clique uses $z$, since $H$ can have no four-clique. Thus in a classified subgraph the positive base vertices induce disjoint triangles and isolated vertices. A negative vertex lies on no triangle and has at most one neighbor in each of these base triangles. Two distinct four-cliques of such a subgraph are disjoint outside $z$.

**Proposition 1.** All vertices of $H$ are positive.

The proof below works by descending along a negative target $t$. In the proof for the inequality alone, the comparison always descends. At deficit one the descent may stop. We will show that in this case the surviving link of $t$ is a star, possibly together with isolated vertices. Even the penultimate step is impossible when one starts from a nonbipartite link.

At an active $x$, take a maximum matching $M$ of its base link, of size $m$. The graph $G-x-M$ is unclassified. Indeed if classified and containing a four-clique, the proof in Lemma 4 of [the equality argument](equality.md) gives a degree-three vertex outside the neighborhood of $x$. If triangle-free, that proof gives $x$ adjacent to all other vertices. Then the base graph is a cone on the bipartite base link at $x$, so is locally bipartite. The equality theorem already excludes this case.

As in that lemma, $xz$ must therefore exist. Put $K=\nu(G)$. The matching extension and the payments for $M$, $xz$ and a minimum link cover at $x$ force $R=G-x-M$ to be near-tight with $\nu(R)=K-m$. For a matched $yt$ with active $y$ we have

$$
\tau(R)=2k-1,\qquad \tau(R+yt)=2k,\qquad
\nu(R+yt-yz)\le k,\qquad k=\nu(R). \tag{1}
$$

Here the last inequality uses $xyz$ in place of $xyt$. We call such a comparison at a negative target $t$ an exchange. More generally require only (1), $F=R+yt$ a proper subgraph of $G$, $t$ negative, $y$ active, and every surviving active vertex positive. Write $R^\ast=F-yz$. This is near-tight, since restoration creates a base triangle through the negative vertex $t$, also present in $R^\ast$. Thus $R^\ast$ is unclassified and $\tau(R^\ast)\ge 2k-1$.

If $t$ is negative in $G$, its link in $H$ is nonbipartite. Take a neighbor $x$ of $t$ and choose the maximum matching at $x$ to cover $t$. This is possible by using an incident edge in place of a matching edge if necessary. Both $x$ and the partner $y$ of $t$ are active. This gives an exchange as above. In every exchange, let $P$ be the link at $t$ in $F$. For this first exchange $P$ is the original link at $t$ with $x$ deleted. Indeed no deleted matching edge other than $yt$ can join two neighbors of $t$ since that edge together with $x,t$ would give a four-clique in $H$. In particular $P-y$ still has an edge, since the original link contains an odd cycle of length at least five.

## 2. When descent stops

For any exchange let $T^+$ be the base link at $y$ in $F$, and $T=T^+-t$ the link in $R$ away from $z$. Choose a maximum matching $M^+=M\cup\lbrace ut\rbrace$ of $T^+$ covering $t$. Its size is $r\ge1$ and $u$ is active. Put

$$
B=R-y-M-ut,\qquad D=B+ut,\qquad h=k-r.
$$

In $R^\ast$ pack $M^+$ at $y$, and pay $M^+$ together with a minimum cover of $T^+$ at $y$. This proves $\nu(B)=h,\ \tau(B)\ge2h-1$. In $R$ replace $yut$ by $yuz$, so $\nu(D-uz)\le h$. Omitting the payment $ut$ from the cover extension when starting with $D$ shows $\tau(D)\ge2h$. The link at $t$ in $D$ is exactly $P-y$, since as before no edge of $M$ can be in $P$.

**Lemma 2.** If $P-y$ has an edge, then $B$ is near-tight and (1) holds at $B,ut$.

**Proof.** Otherwise $B$ is classified. The triangle at $t$ in $D$ must use $ut$, say $utc$. The vertex $c$ is active. Thus $uc$ lies in a four-clique of $B$ since $u,c$ are positive. Take a maximum packing of $B$ avoiding $uc,uz$ by using the face opposite $u$. It also avoids $tc$, since $t$ is negative. Appending $utc$ gives $h+1$ triangles in $D-uz$, impossible. Thus $B$ is near-tight. Since $\tau(D)\ge2h$ we have equality and obtain (1). $\square$

Call the exchange terminal if $P-y$ has no edge.

**Lemma 3.** In a terminal exchange $r=1$, $\nu(F-y)=k-1$, $F-y$ is classified and every base triangle through $y$ in $F$ contains $t$.

**Proof.** In this case $D$ has no triangle through $t$, so $\tau(B)=\tau(D)\ge2h$. Both $B$ and $D$ are classified. Indeed adding $ut$ creates no triangle. The cover extension to $R^\ast$ using $D$, $M$ and the link cover payments costs exactly $2h+(r-1)+r=2k-1$. It cannot omit any payment for $M$.

No member of $M$ has a negative endpoint. Otherwise say $ab\in M$ with $b$ negative. Restoring $ab$ to $D$ could only create base triangles $abc$ in which $a,c$ are active. The edge $ac$ belongs to a four-clique of $D$, and $b$ sees at most one vertex of that clique. Choose a minimum cover of $D$ containing $ac$ if necessary. Then the extension to $R^\ast$ can omit $ab$, since the link cover handles all triangles at $y$. This contradicts equality.

The same conclusion holds for any maximum matching of $T^+$ covering $t$. A negative vertex $b\ne t$ in $T^+$ can therefore have no neighbor except possibly $u$. A neighbor unmatched by $M^+$ allows an augmentation. A neighbor matched in $M$ permits a switch retaining $ut$ and matching $b$. This also proves that if any such $b$ sees $u$, then $u$ is the sole neighbor of $t$ in $T^+$. Indeed a different neighbor of $t$ could be used to cover $t$ in a maximum matching if matched in $M$, by replacing that matching edge and $ut$ by its edge to $t$ and $ub$. If this neighbor were unmatched it would give the corresponding augmentation. Both alternatives are impossible.

Every positive-positive edge of $T^+$ outside $M$ already lies in a four-clique of $D$. We can include them all in one minimum cover of $D$, since at most two vertices of $T^+$ lie in any such clique by bipartiteness. If no negative vertex except $t$ is nonisolated in $T^+$, pay $M$ and $yz$ beyond this cover to meet all of $R$. The cost $2h+r$ forces $r=1$. If there is another nonisolated negative vertex, all negative contacts in $T^+$ are at $u$ by the previous paragraph. Adding $yu$ as well now covers $F$ at cost $2h+r+1$, again forcing $r=1$.

Thus $M$ is empty and $F-y=D$ is classified. In the second case all edges of $T^+$ would be at $u$. In fact $ut$ and $ub$ have no common endpoint other than $u$ and $T^+$ is bipartite of matching number one. No positive base neighbor $v$ of $y$ other than $u$ can exist in this case. Indeed take all base triangles of $D$, then append $yub,yvz$ in $R$. The edge $ub$ is free since $b$ is negative, and the base triangles use no spokes, yielding $h+2>k$ triangles. But with $u$ the only positive base neighbor of $y$, paying just $yu$ beyond a minimum cover of $D$ covers $F$ too cheaply. This excludes the second case. In the first case one still needs to exclude a positive-positive edge of $T^+$. Since the matching number is one and $ut$ is present, it would have to be incident to $u$. Say $uv$ is such an edge. Then $u,v$ are in a common four-clique of $D$. A further positive neighbor $a$ of $y$ lies outside this clique since $T^+$ is bipartite. In that case a maximum packing of $D$ avoiding $uv,az$ extends by $yuv,yaz$ in $R$, giving $k+1$ triangles. Thus $u,v$ are the only positive neighbors of $y$. Choose a minimum cover of $D$ containing $vz$, then add $yu$, which covers all base triangles at $y$ since they must meet both $ut,uv$ in the bipartite link. Again the cost is too small for $F$. This proves the lemma. $\square$

## 3. The last nonterminal exchange

Take an exchange with $P-y$ nonempty in edges and as few vertices as possible. Such an exchange exists by the original odd cycle in Section 1 if there is a negative vertex in $G$.

**Lemma 4.** The vertex $t$ has exactly one neighbor $u$ in $T^+$, and some maximum matching of $T^+$ misses $t$.

**Proof.** For each possible partner $u$ of $t$ in a maximum matching, Lemma 2 gives a smaller exchange and the new link at $t$ is $P-y$. By minimality every edge of $P-y$ must touch $u$. If there are two possible partners $u,u'$, the edge $uu'$ must be present. But both are adjacent to $y$ in the triangle-free graph $P$, a contradiction.

If every maximum matching covers $t$, its unique possible matching edge is forced. Deleting $M^+$ from $T^+$ would then lower the matching number. Since $B$ is near-tight by Lemma 2, paying $M^+$ and the cheaper cover of $T^+-M^+$ at $y$ would cover $R^\ast$ too cheaply. So there is a maximum matching missing $t$. Each neighbor of $t$ in $T^+$ is matched in this matching and can become its partner by one switch. Uniqueness proves the claim. $\square$

Write a maximum matching missing $t$ as $M\cup\lbrace uv\rbrace$ so that $M^+=M\cup\lbrace ut\rbrace$ has the same size $r$. In particular $v$ does not see $t$ in $F$. As before $D=R-y-M$, $B=D-ut$ and $h=k-r$. Lemma 2 gives the smaller exchange at $u,t$ with restoration $D$. It is terminal by minimality. By Lemma 3 applied there,

* $Q=D-u$ is classified, with $\nu(Q)=h-1$, since the augmented matching size there was one.
* Every base triangle of $D$ through $u$ contains $t$. There is at least one such triangle $utc$ because $P-y$ is nonempty.

The graph $D$ has cover number $2h$ and is unclassified because of $utc$. Hence $\nu(D)=h+1$, with the upper bound from restoring one edge to $B$. Every maximum packing of $D$ must use $uv$, since otherwise the $r$ matching triangles for $M\cup\lbrace uv\rbrace$ could be appended at $y$ in $R$.

**Lemma 5.** The vertex $u$ has exactly two positive base neighbors in $D$, namely $c$ and $v$, and $utc$ is its only base triangle there.

**Proof.** The vertex $c$ is active. If it were the only positive neighbor then every triangle at $u$ would use $uc$, since every third vertex in a base triangle on $ut$ must be active. This contradicts $\tau(D)=2h$. For any other positive neighbor $a$, take all base triangles of $Q$, then $utc,uaz$. These are edge-disjoint since $t$ is negative and no spoke was used in $Q$. This is a maximum packing of $D$, so it uses $uv$. As $v$ is not adjacent to $t$, the only possibility is $a=v$. The same nonadjacency proves uniqueness of $utc$. $\square$

**Lemma 6.** Every edge of $M$ joins positive vertices. Moreover in $T^+$ every edge incident with a negative vertex is at $u$.

**Proof.** The cover extension from $B$ to $R^\ast$ by $M^+$ and the minimum link cover at $y$ is exact by Lemma 2. Each payment for $ab\in M$ is necessary. A minimum cover of $B$ can use $uz$ together with arbitrary minimum covers of the four-cliques of $Q$, since every triangle at $u$ in $B$ uses $uz$.

Suppose $b$ is negative. An additional triangle $abc$ on restoring $ab$ must have $a,c$ active. Here $c$ cannot be $u$, since $a,b,u$ would form a triangle in $T^+$. Therefore $ac$ is in a four-clique of $Q$. Since $b$ sees at most one vertex of that clique, the cover above can include $ac$ to pay for every additional triangle. We could omit the payment $ab$, a contradiction.

Now take any negative $b\ne t$ in $T^+$. An edge to a vertex unmatched by $M^+$ would enlarge the matching. An edge to an endpoint $a$ of $M$ could replace its matched edge, yielding another maximum matching containing $ut$ and matching $b$. The exclusion of a matched negative endpoint in the previous two paragraphs still applies. Indeed Lemma 2 and terminality hold for every maximum matching containing $ut$, so Lemma 3 still gives a classified $Q$ and all base triangles at $u$ in the corresponding $D$ still use $t$. This alternative is therefore excluded. Finally $t$ itself sees only $u$ by Lemma 4. $\square$

## 4. The saving

Put $m=|M|=r-1$. Choose a minimum cover of $Q$ paying every positive-positive edge of $T^+$ other than those in $M$ or incident with $u$. All these edges lie in $Q$ and at most one lies in each four-clique since $T^+$ is bipartite. Extend this cover to $F$ by paying $M$ and

$$
yz,\quad yu,\quad uv,\quad uc.
$$

The first two handle the remaining triangles at $y$ by Lemma 6. The last two handle all triangles at $u$ in $D$ by Lemma 5. This gives a cost of $2h-2+m+4=2h+m+2$, whereas $\tau(F)=2k=2h+2m+2$. Thus $m=0$.

No positive base neighbor $a$ of $y$ other than $u,v$ exists in $R$. Otherwise a packing of $D-uv-az$ extends by $yuv,yaz$ in $R$. Hence this remainder has packing number at most $k-2=h-1$ and cover number at least $\tau(D)-2=2h-2$. It must be classified. But it contains $utc$ through a negative vertex, impossible.

Now all triangles at $y$ are met by $yu,vz$, by Lemma 6 and the fact that $T^+$ has matching number one and contains both $ut,uv$. In $D$, $uc,vz$ suffice beyond a cover of $Q$ by Lemma 5. Thus $yu,vz,uc$ beyond $Q$ cover all of $F$, at total cost $2h+1<2k$. This proves Proposition 1. $\square$

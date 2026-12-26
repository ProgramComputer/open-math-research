# Link components and odd cycles

Addendum to [the core reduction](bipartite-core.md), 26 December 2026. The hypotheses and notation are as there. The vertex cover number of an ordinary graph $J$ is written $\beta(J)$ and its matching number $\mu(J)$.

**Theorem 1.** Assume $W$ is near-tight, satisfies the joint assertion on every subgraph, and has $r(W)\le\nu(W)-2$. Suppose its unclassified component is not a five-wheel. At a vertex $y$, let $A$ be the vertices of one component $J$ of the link that has an edge. Suppose $J$ is bipartite or a cycle of length at least five. Other components of the link may be nonbipartite. Take any maximum matching $M$ in $J$. Then

$$
B=W-\lbrace ya:a\in A\rbrace-M
$$

is near-tight of packing number $\nu(W)-|M|$, has $r(B)\le\nu(B)-2$, and its unclassified component is not a five-wheel.

The point is that a vertex with a nonbipartite link may still admit a reduction. Also, a cycle of odd length at least five fails König's equality by just one. The matching edges that we pay for reduce its ordinary vertex cover cost by that one, while leaving enough flexibility to test each paid edge.

**Proof.** Deleting just the spokes into a link component does not affect the arguments for a bipartite link. Indeed $B$ keeps all the other triangles at $y$, and no triangle uses one deleted and one retained spoke since the corresponding neighbors would lie in the same component. Each option and its marks are defined off $y$ as before. A clique of $B$ still meets $A$ in at most two vertices. The five-wheel conclusion of Lemma 4 concerns the one unclassified triangle component. Other triangles at $y$ using no edges of the wheel may remain.

Consider an odd cycle of length $2m+1$ with $m\ge2$. The link component is triangle-free. Every maximum matching $M$ leaves one vertex uncovered. The graph $J-M$ consists of a two-edge path through that vertex and $m-1$ isolated edges. Thus $\beta(J-M)=\mu(J-M)=m$. Every edge of $M$ touches at least one of the isolated edges of $J-M$, since the two neighbors of the uncovered vertex are nonadjacent. In particular each given member of $M$ can be touched by a suitable minimum vertex cover of $J-M$.

As in the core reduction, put $h=\nu(W)$. Pay $M$ and spokes on a minimum vertex cover of $J-M$. The total extension cost is $2m$, giving $\nu(B)=h-m$ with $B$ near-tight or classified.

If $B$ is classified, take a matching $N$ of size $m$ in $J-M$. Any option on $M$ could be used with $N$ at $y$ and a full packing in the units of $B$, by the second rule of Section 2 of the core reduction. Hence there are no such options. A minimum cover of $B$ and $m+1$ spokes for the cycle now suffice, too few if $m\ge3$. For $m=2$, no edge of $J-M$ can lie in a unit of $B$. Otherwise pay that edge in a minimum cover there, and only two spokes are needed to cover the remaining four-edge path. Thus the five-wheel at $y$ is a whole component of $W$ and the rest is classified, contrary to the hypotheses.

Hence $B$ is near-tight for every maximum matching. If $C$ is a minimum cover of $B$, each $i\in M$ has an option avoiding $C$. Otherwise choose the minimum vertex cover of $J-M$ touching $i$ and omit the payment for $i$. Also $\beta(J-M-C)=m$, since otherwise we could save a spoke. The graph $J-M-C$ is bipartite and so has a matching $N$ of size $m$. Applying the option property in turn to $N$ shows that every edge of $N$ lies in a triangle of $B$. This proves the full conclusion of Lemma 3 of the core reduction.

The remaining cases now follow directly.

* If $B$ has an unavoidable edge, the minimum cover paying it and the edges of $J$ in the remaining units, as at the start of Lemma 4, forces $m\le1$.
* If $r(B)=\nu(B)-1$ and there is no unavoidable edge, the choices of minimum cover in Lemma 5 force $m\le1$. This uses only that $J$ is triangle-free and Lemma 3, before its analysis of two edges meeting in a star.
* If the unclassified component of $B$ is a five-wheel, Lemma 6 localizes $N$ to the wheel. Its proof up to the conclusion $m=1$ uses only triangle-freeness of $J$ and Lemma 3. Indeed each option must use a wheel mark, both ends of its base cannot belong to the wheel by the minimum cover test, and the remaining possibility requires two rim vertices outside $A$. This excludes a matching of two rim edges.

All three alternatives are impossible since $m\ge2$. $\square$

**Corollary 2.** In [Theorem 1 of the first-failure consequence](first-core.md), the exceptional subgraph may be chosen so that every link component contains an odd cycle and no link component is itself a cycle of length at least five.

**Proof.** Choose a smallest exceptional subgraph by edge count. Its links have no isolated vertices since every edge lies on a triangle. Apply Theorem 1, retaining only the exceptional component as in Section 6 of the core reduction. $\square$

In particular when a link has no triangle, each of its components in this smallest subgraph has at least six vertices. At order five the only triangle-free nonbipartite link component is the five-cycle itself.

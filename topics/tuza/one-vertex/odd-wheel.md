# When one vertex meets every odd wheel

Research theorem toward [Tuza's conjecture](https://doi.org/10.1007/BF01787705). Use the edge packing and edge cover notation of the [independent transversal proof](protected.md). No Lean or Rocq claim.

**Theorem 1.** Let $G$ be finite and simple. If some $z\in V(G)$ belongs to every odd wheel in $G$, then $\tau(G)\le 2\nu(G)$.

Here an odd wheel consists of an odd cycle together with a vertex adjacent to the whole cycle. It need not be induced. We allow a cycle of length three. Call edges at $z$ spokes. The vertex $z$ may occur on the rim of one wheel and at the center of another. Equivalently every neighborhood in $H=G-z$ induces a bipartite graph, since an odd cycle in such a neighborhood gives exactly a wheel in $H$.

[Aparna Lakshmanan, Bujtás and Tuza, Theorem 3, p. 384](https://doi.org/10.1007/s00373-011-1048-8) cover the case without odd wheels. We use the exchange of two edge deletions from the [companion theorem](protected.md). The bipartitions can now vary from vertex to vertex. Both endpoints of each matched edge will be available for the exchange.

## 1. All spokes are present in a first failure

Choose a counterexample with the fewest vertices. For a vertex $x$ of $H$, let $T_x=H[N_H(x)]$. A matching in $T_x$ gives edge-disjoint triangles at $x$. A vertex cover pays for the triangles at $x$ avoiding $z$ by taking the edges from $x$ to the cover. Passing to a graph with $x$ and the matching deleted also requires paying the matching edges themselves. We use this operation as in [Puleo, Lemma 4.4](https://arxiv.org/pdf/1308.2211v3#page=10). Each residual graph here has the required neighborhood property by taking subgraphs away from $z$.

**Lemma 2.** Each $x\in H$ sees $z$, has degree at least four in $H$ and has a perfect matching in $T_x$.

**Proof.** If $xz$ is absent, a maximum matching $M$ and a minimum vertex cover in $T_x$ give an extension from $G-x-M$ costing $2|M|$ for $|M|$ added triangles, by König's theorem. This contradicts minimality. Thus every spoke to $z$ exists. If $w$ is unmatched, pack $xwz$ as well. Delete $wz$ too, paying $xz,wz$ in addition. This again contradicts minimality. Hence the degree is even. An isolated vertex in $H$ can be deleted. In degree two, with adjacent neighbors $y,t$, pack $xyt$, pay $xz,yt$ and use $G-x-yt$. These payments cover every triangle lost in the deletion. $\square$

## 2. A pair of edge deletions

Consider a graph $R$ on fewer vertices with all spokes present, and a missing edge $yt$ away from $z$ such that every neighborhood in $(R+yt)-z$ is bipartite. Call the instance tight when

$$
\tau(R)=2\nu(R),\qquad
\tau(R+yt)=2\nu(R)+1,\qquad
\nu(R+yt-yz)=\nu(R).
\tag{1}
$$

Here $y$ is the distinguished endpoint. Deleting $yz$ from $R+yt$ lowers its cover number by at most one. Thus $R+yt-yz$ also has cover number $2\nu(R)$ by minimality of the counterexample.

**Lemma 3.** There exists a tight instance in which $y$ has a neighbor outside $z$ in $R$.

**Proof.** Choose $x$ as above, take a perfect matching $M$ of $T_x$ and set $R=G-x-M$. Pack the matching triangles. Pay $M$, the edges from $x$ to a minimum vertex cover of $T_x$ and $xz$. Then

$$
2\nu(G)+1\le\tau(G)\le\tau(R)+2|M|+1
\le2\nu(R)+2|M|+1\le2\nu(G)+1.
$$

All inequalities are equalities. For each edge $yt\in M$ its payment is necessary, since the payments at $x$ hit all triangles there. Thus $\tau(R+yt)=\tau(R)+1$. A packing of $R+yt-yz$ extends using $xyz$ instead of $xyt$. Its size is therefore at most $\nu(R)$, and its cover number gives the reverse inequality by minimality. This works for either endpoint. Each endpoint loses just two neighbors in $H$, so still has at least two. $\square$

Choose such an instance of minimum order. Write $T$ for the link of $y$ in $R-z$ and $T^+$ for that in $(R+yt)-z$. Both are bipartite and $T=T^+-t$.

**Lemma 4.** The graph $T$ has no perfect matching.

**Proof.** If $M$ is perfect then a cover of $T$ of size $|M|$ may fail to cover $T^+$. Instead choose the entire side opposite $t$ in a bipartition of $T^+$. This side has size $|M|$ since $T$ has a perfect matching. It covers $T^+$. Put $B=R-y-M$. The same payments as in Lemma 3 now extend a cover even to $R+yt$. The packing extends into $R$. By (1),

$$
2\nu(R)+1\le\tau(B)+2|M|+1\le2\nu(B)+2|M|+1\le2\nu(R)+1.
$$

For either endpoint of each edge of $M$ the argument of Lemma 3 gives a tight instance in $B$. Restoring the matched edge leaves a subgraph of $R$ away from $z$. Hence by minimum order every matched vertex has no neighbor in $B-z$. In $R-z$ the component of $y$ consists of $y$, its neighbors and exactly the matching edges among them, with no edges leaving this component. Its vertices do not include $t$.

Delete this component. Pack the $|M|$ matching triangles at $y$ in $R$. Pay $yz$ and $M$. These cover all lost triangles even in $R+yt$ because the only new triangle is $ytz$. The cost is at most $2|M|$ since $y$ has a neighbor away from $z$. This contradicts (1). $\square$

## 3. Exposed neighbors

Write $r$ for the maximum matching size in $T$. The size in $T^+$ must be $r+1$. Otherwise take a maximum matching $M$ of $T$ leaving $w$ unmatched. Pack its triangles and $ywz$ in $R$. Pay $M$, the edges from $y$ to a minimum vertex cover of $T^+$, and $yz,wz$. The residual graph is $R-y-M-wz$. The extension costs $2r+2$ even for $R+yt$, contrary to (1).

Let $W$ be the neighbors of $t$ in $T^+$ that some maximum matching of $T$ leaves unmatched. This set is nonempty by deleting the edge at $t$ from a maximum matching of $T^+$.

**Lemma 5.** Every $w\in W$ has precisely the neighbors $y,t$ in $R-z$.

**Proof.** Take a maximum matching $M$ in $T$ leaving $w$ unmatched. In $R+yt-yz$ pack the triangles of $M\cup\lbrace wt\rbrace$ at $y$. Pay those matching edges and the edges from $y$ to a minimum vertex cover of $T^+$. In $R$ pack the triangles of $M$ and $ywz$. Pay $M$, the edges from $y$ to a minimum vertex cover of $T$, and $yz,wz$. The two remainders are

$$
B=R-y-M-wt,\qquad B+wt-wz .
$$

Each reduction costs $2r+2$ for $r+1$ triangles. By equality in both starting graphs, both residual graphs attain equality with the same packing number. Restoring $wt$ to $B$ increases the cover number by one, since otherwise we could omit its payment in the first reduction. Thus $(B,wt)$ is tight with $w$ distinguished. Every spoke is present in $B$ and $B+wt$ is a subgraph of $R$. By minimality $w$ has no neighbor outside $z$ in $B$. Only $y,t$ were lost. $\square$

There is only one such $w$. Given two, pack $yw_1z$ and $tw_2z$ in $R$. Pay $yz,tz$ and delete the two vertices $w_1,w_2$ and those paid edges. Each of these vertices has no further triangle since $yt$ is missing. The smaller graph gives a saving of two against the equality in (1).

Use a bipartition of $T^+$ with $t$ on the second side. A minimum vertex cover $K$ of $T$ can contain every first-side vertex matched in every maximum matching, by the alternating path construction in [Lemma 9](protected.md). In particular $K$ contains all neighbors of $t$ in $T^+$ except $w$.

Choose $M$ as in Lemma 5. Delete $y,w$ and $M$. A packing extends into $R$ by the matching triangles and $ywz$. A cover extends to $R+yt$ by taking $M$, the edges from $y$ to $K$, and $yz,wt$. The triangle $ytz$ meets $yz$. Every other new triangle using $yt$ meets the cover by the choice of $K$ or via $wt$. The only triangle at $w$ avoiding $y$ is $wtz$. This costs $2r+2$ for $r+1$ triangles, contradicting (1). This proves Theorem 1. $\square$

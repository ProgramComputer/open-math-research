# Excluding a triangular link component

Proposed continuation of [the exposure restriction](exposure.md). Use its setting of a smallest exceptional graph $W$. The hypotheses of the [near-tight core reduction](bipartite-core.md) remain in force.

**Theorem 1.** No connected component of a link in $W$ is a triangle.

This is the first case where a link component contains a triangle and hence is outside the triangle-free matching argument. Deleting the spokes and one side of the triangle preserves a deficit of one. The exposure restriction then forces every attached unit of the remainder to account for **two** new edges in the original graph. This confines all such attachments to one place.

## 1. A near-tight remainder

Suppose the link at $y$ has a component consisting of the triangle $abc$. The four-clique $yabc$ has no external triangles through its three edges at $y$. By Corollary 2 of the exposure restriction all three of $ab,ac,bc$ must have external triangles.

Set $h=\nu(W)$ and

$$
B=W-\lbrace ya,yb,yc,ab\rbrace.
$$

Pack $yab$ and cover the lost triangles by $ab,yc$. Hence $\nu(B)=h-1$ and $B$ is near-tight, since classification would give $r(W)\ge h-1$. Note that $ac,bc$ both lie on triangles of $B$ by the external triangles just found. No minimum cover of $B$ contains both these edges, since otherwise the single further payment $ab$ would suffice.

For a clique $U$ of order four or five in $B$, every exposure gained on returning to $W$ must come from a triangle on $ab$, or from $yac$ or $ybc$. In the latter two cases the new exposure is also given by $abc$. Consequently any newly exposed edge in $U$ touches $a$ or $b$. The clique misses at least one of these two vertices.

There is no isolated unit in $B$. Indeed all its exposures in $W$ would share a vertex, impossible for a four-clique by Theorem 1 of the exposure restriction. In a five-clique having no exposures in $B$ there can be at most one new exposure, since two different tips of $ab$ in that clique would be adjacent, giving an exposure in $B$ already by a triangle through the missing endpoint. This also contradicts Corollary 2 there.

**Lemma 2.** If $U$ has just one exposed edge in $B$, then after possibly interchanging $a,b$ it contains $a$ and two neighbors $p,q$ of $b$. The one exposed edge in $B$ is $pq$, and $bpq$ is an external triangle.

**Proof.** At least two exposures must be gained. They have the form $ap,aq$ where $p,q$ are distinct tips of $ab$, including the possible tip $c$. Their adjacency gives $bpq$ in $B$. A third neighbor of $b$ in $U$ would give more exposed edges in $B$, so these are exactly the two. $\square$

Since $W$ is smallest, the only triangle component of $B$ is a five-wheel or has clique rank $h-2$. We consider the possibilities for this component.

## 2. An unavoidable edge

Suppose $g$ lies in every maximum packing of $B$. Then $F=B-g$ is classified by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). Its units have total rank $h-2$, which is positive since $W$ contains a four-clique and $r(W)\le h-2$.

Each such unit has at most one exposed edge in $B$, since over all pages of $g$ each unit sees at most one edge. Indeed the unit misses at least one endpoint of $g$, and two of that missing vertex's neighbors in the unit would put it there too. By Section 1 each unit has exactly one exposure. Choose a unit $U$ as in Lemma 2. The triangle $bpq$ must use $g$, since $pq$ belongs to $U$ in $F$. Thus $g=bp$ after relabeling.

There is no second unit. By the same argument it would have to contain $a,p$, since $b$ is incident with $g$ and $a$ is not. This is impossible as it already shares $ap$ with $U$. The full packing number of $B$ is therefore the rank of $U$ plus one.

Every triangle of $B$ outside $U$ contains $bp$. The edge $ac$ cannot occur there as $ab$ is absent, so $c\in U$. Since $b$ sees $c$, we have $c\in\lbrace p,q\rbrace$. In a minimum cover of $B$ we may pay both $g$ and $ac$. This excludes $c=p$ by the two-edge test of Section 1. Thus $c=q$.

There is no further tip $t$ of $ab$ off $y$ other than $c,p$. Indeed any such tip lies outside $U$ by Lemma 2. Then $yac,abt,bcp$ can be packed with a maximum packing of $U$ avoiding its incident edges $ac,cp$. This gives $h+1$ triangles. Consequently a minimum cover of $B$ paying $bp,ac$ covers also $abc,abp,yac$. Adding $yb$ covers everything, a contradiction.

## 3. One or more attachments

Suppose there is no unavoidable edge and the component of $B$ has rank $h-2$. Use the list in [Lemma 5 of the near-tight core reduction](bipartite-core.md). In a five-clique missing an edge, $a,b$ must be the two nonadjacent vertices and $c$ a core vertex, since $ac,bc$ lie on triangles. Paying $ac,bc$ and the edge between the other core vertices violates the two-edge test.

Otherwise a central clique $D$ has at least one attached unit $U$ sharing an edge with it. The attachment edge is the only exposure of $U$ in $B$. By Lemma 2 take $a,p,q$ in $U$ and $bpq$ in $D$. In particular $b\in D$ and $a\notin D$. Any other attached unit must contain $a$, since its corresponding external triangle is in $D$ and the endpoint in the external triangle must be $b$. But two attached units already meet at a shared vertex of $D$, and cannot share $a$ as well. Hence there is just one.

The support edges $ac,bc$ put $c$ in both cliques, so write their intersection as $c,p$. In $U$ choose an optimum packing avoiding $ac,ap$. In $D$ take one avoiding $bp,cp$. These choices are disjoint and attain $\nu(B)$, since one avoids the shared edge and the packing numbers of the two cliques sum to $\nu(B)$. We may append both $yac$ and $abp$, a contradiction.

## 4. The five-wheel

Suppose finally the component of $B$ is a five-wheel. It contains $a,b,c$ and $a,b$ are nonadjacent. Thus $a,b$ are rim vertices at distance two. If $c$ is the center we may include both spokes $ac,bc$ in a minimum cover. Therefore $c$ is their common rim neighbor. Write the order as $a,c,b,p,q$ and the center as $d$.

There is no other tip of $ab$ off $y$ than $c,d$. An additional tip $t$ would be outside the wheel. Then we could pack $abt,yac$ with two wheel faces avoiding the rim edge $ac$, too many. But $ac,bd,qd$ cover all five faces and also $abc,abd,yac$. The further payment $yb$ gives a cover of $W$ of size four, contrary to $h=3$ and near-tightness.

This proves Theorem 1. $\square$

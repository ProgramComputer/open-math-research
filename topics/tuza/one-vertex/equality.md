# Equality when one vertex meets every odd wheel

Partial theorem for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No formal verification or priority claim.

## 1. The statement

For a finite simple graph $G$, let $\nu(G)$ be the largest size of a packing of edge-disjoint triangles and let $\tau(G)$ be the least number of edges meeting all triangles. [Zsolt Tuza](https://doi.org/10.1007/BF01787705) asked whether $\tau(G)\le 2\nu(G)$ holds for every graph. A triangle component is the union of the edges of a connected set of triangles maximal under adjacency by sharing an edge. The two parameters are additive over triangle components. Edges on no triangle play no role.

Call a graph locally bipartite if the link of every vertex, the graph induced by its neighbors, is bipartite. Equivalently it contains no odd wheel, with a rim of length three allowed. In particular it has no four-clique.

**Theorem 1.** If $G-z$ is locally bipartite for some vertex $z$, then $\tau(G)\le2\nu(G)$. Equality holds precisely when every triangle component is a four-clique. Every such four-clique contains $z$.

**Corollary 2.** Suppose that deleting one vertex and either one edge or all three edges of one triangle leaves a locally bipartite graph. Then $\tau(G)\le2\nu(G)$.

The [one-vertex theorem](odd-wheel.md) gives the inequality in Theorem 1. Here we prove the equality assertion, then use the strict saving in every other case to allow the additional deletion. All orders and degrees are unrestricted.

The joint approach to the inequality and the equality case, the triangle deletion argument in Lemma 3 below and the use of graphs with a deficit of one come from Ruilin Shi's [working paper of 12 December 2026, Introduction and Section 2](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L52-L206) and [section on reductions costing one additional edge](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2375-L2416). That paper studies four- and five-clique components under density conditions. Here the exceptional vertex rules out five-cliques. We supply the local arguments we need.

The main obstacle is a change in the induction. In the inequality proof a smaller graph forced to satisfy $\tau\ge2\nu$ is tight. In the equality proof we often have only $\tau\ge2\nu-1$, so two different outcomes are possible. To manage them, we compare two graphs obtained by deleting alternative edges at the same vertex. We carry this comparison further whenever the cover number is odd. When a proper remainder has $\nu\le h$ and $\tau\ge2h-1$, even cover number forces equality at $\nu=h$. The triangle components are then known by induction, so we can use their exact packing and cover choices. The key extra flexibility is the two-edge avoidance in Lemma 6.

## 2. A first failure of the equality assertion

Call a graph **classified** when every triangle component is a four-clique, allowing graphs without triangles. Such a graph has $\tau=2\nu$ since a four-clique has packing number one and cover number two. A cover there can consist of any two opposite edges. Call a graph **near-tight** when $\tau=2\nu-1$.

Suppose Theorem 1 fails. The inequality holds by the one-vertex theorem, so choose an unclassified graph $G$ attaining equality with the fewest edges, then the fewest vertices. Put $K=\nu(G)$ and $H=G-z$. Every subgraph is in the same class. If $z$ is absent the graph itself is locally bipartite, so we can delete any vertex as the exception in a nonempty subgraph. Consequently a proper subgraph with packing number $h$ has cover number at most $2h-1$ unless it is classified. Every four-clique lies through $z$. Thus distinct classified components in a subgraph are disjoint outside $z$.

A triangle avoiding $z$ is a base triangle. We call $uz$ the spoke at $u$, and a graph containing $z$ with all its spokes present a cone. In a classified cone the base graph is a disjoint union of triangles and isolated vertices. Indeed every base edge lies in a triangle with $z$, so belongs to one of the four-cliques. In a classified graph with just the spoke at $u$ missing, deleting $u$ leaves a classified cone. Also $u$ can have at most one neighbor in each base triangle. A second one would put $u$ in a triangle, hence in a four-clique through $z$.

**Lemma 3.** The graph $G$ is a single triangle component, every edge is in at least two triangles, and every vertex has degree at least four.

**Proof.** The first assertion follows from minimality and additivity, including removal of isolated vertices. For any triangle $T=abc$ let $F=G-E(T)$. We have

$$
2K\le \tau(F)+3\le 2\nu(F)+3\le 2K+1.
$$

The final inequality follows by appending $T$. Thus $\nu(F)=K-1$. Suppose $\tau(F)=2K-2$, so $F$ is classified. A page on a pair of $a,b,c$ is a triangle on that pair and an outside tip. At least two pairs must have pages, or paying one extra edge covers all lost triangles. Two different pairs cannot have pages with different tips. Indeed those two pages would be edge-disjoint and could be appended to a maximum packing of $F$. Each four-clique contains at most one vertex of $T$ and can avoid all required edges by using the face opposite that vertex.

All pages therefore use the same tip $d$, and $abcd$ is a four-clique. If any spoke from $d$ to $T$, say $ad$, belongs to a triangle of $F$, a minimum cover of $F$ containing $ad$ exists. Adding $bc$ suffices, impossible. Otherwise the four-clique is a whole triangle component of $G$, again impossible.

It follows that $\tau(F)=2K-3$. Adding the three edges of $T$ to a minimum cover of $F$ gives a minimum cover of $G$. Each added edge must meet a second triangle that neither other added edge meets. A vertex of degree at most two is now excluded. At a vertex of degree three its neighbors must form a triangle. Take a minimum cover containing all three edges of a triangle through that vertex. Replacing the two edges at the vertex by its third incident edge still covers all triangles, since the opposite edge of the chosen triangle remains paid. This contradiction proves the lemma. $\square$

We use the [matching reduction of Puleo, Definitions 4.1–4.2 and Lemmas 4.3–4.4](https://arxiv.org/pdf/1308.2211v3#page=9). A matching in a link at $x$ gives a packing by adjoining $x$ to each edge. To pay for a vertex cover of the link, buy the edges from $x$ to that cover. By König's theorem in a bipartite graph, a minimum vertex cover has size equal to the maximum matching size.

**Lemma 4.** The vertex $z$ is universal. For each base vertex $x$, the link $T_x$ in $H$ has a perfect matching and minimum degree at least two. For every maximum matching $M$ in $T_x$ the cone $B=G-x-M$ is near-tight with $\nu(B)=K-|M|$.

**Proof.** We will need to exclude a classified remainder first when $xz$ is missing and then when $z$ is known to be universal. Consider deleting $x$ and $M$, possibly also deleting $uz$ where $u$ is a base neighbor of $x$ missed by $M$ and $xz$ is present. All edges deleted away from $x$ form a matching. Write $B'$ for such a remainder.

If $B'$ has a four-clique, it contains a base triangle. At least one vertex $c$ of this triangle is not a base neighbor of $x$, since $H$ has no four-clique. Then $c$ is untouched by the deleted matching and is not adjacent to $x$. Every edge at $c$ outside the clique would lie on no triangle of $B'$ because classified components are disjoint outside $z$. It can gain at most one triangle on restoring the deleted edges, using a matching edge at its other end. Thus $c$ has degree three in $G$, contrary to Lemma 3.

If $B'$ has no triangle, every vertex of $G$ other than $x$ must be adjacent to $x$. Otherwise any edge at a nonneighbor would likewise gain at most one triangle. In particular $xz$ exists. If we deleted just $M$ after $x$ and $z$ was already known to be universal, every base edge of $H-x$ must then belong to $M$. This violates the degree bound. If we also deleted $uz$ with $z$ universal, every base edge of $H-x$ outside $M$ must be incident with $u$. Every base vertex other than $x,u$ needs at least three base neighbors, so must be matched and adjacent to $u$. The endpoints of any matching edge then form a triangle with $u$ in $T_x$, impossible. There is such a vertex by Lemma 3.

Now if $xz$ is absent, pack $M$ at $x$ and pay $M$ together with a minimum vertex cover of $T_x$ at $x$. This costs $2|M|$ beyond a cover of $G-x-M$. Since $G$ attains equality, that remainder would attain equality and be classified, which was just excluded. Thus all spokes exist.

If $M$ misses $u$, additionally pack $xuz$ and pay $xz,uz$, using the remainder $G-x-M-uz$. Equality would again force this remainder to be classified. Hence $M$ is perfect. Put $m=|M|$. We have proved that $B=G-x-M$ is unclassified. Appending $M$ at $x$ and paying $M$, a minimum link cover at $x$ and $xz$ gives

$$
2K\le\tau(B)+2m+1\le 2\nu(B)+2m\le2K.
$$

This proves the assertion about $B$. If $T_x$ has a vertex of degree one, its edge belongs to every perfect matching. Then $T_x-M$ has a vertex cover of size at most $m-1$. The matching payments already hit the removed link edges, so replacing the link cover by this smaller one saves a payment, impossible. Isolated vertices are excluded by perfectness. $\square$

## 3. The exchange at deficit one

**Lemma 5.** There exists a proper cone $R$ in $G$, with a missing base edge $yt$ such that $F=R+yt$ is still a proper subgraph of $G$, and with the following properties. Write $k=\nu(R)$ and $R^\ast=F-yz$. Then

$$
\tau(R)=2k-1,\qquad \tau(F)=2k,\qquad \nu(R^\ast)\le k. \tag{1}
$$

Both $y,t$ have base neighbors in $R$, and $F$ is unclassified.

**Proof.** Use $R=B$ and $yt\in M$ from Lemma 4. Restoring $yt$ raises the cover number by one. Otherwise we could omit its payment in the last display of Lemma 4 since the full link cover and $xz$ pay for all triangles at $x$. A packing of $R^\ast$ extends by the matching triangles at $x$, replacing $xyt$ by $xyz$. Hence its size is at most $K-m$. Every base vertex has at least four base neighbors by Lemma 4, since its link is bipartite of minimum degree at least two. Each of $y,t$ loses only $x$ and the other endpoint in $R$. In $F$ each has at least three base neighbors, which excludes a classified cone. $\square$

**Why both endpoint conditions matter.** Consider the cone over the path $y,a,b$ and one isolated base vertex $t$. Restoring $yt$ extends the base to a path of length three. The cover rises from one to two and $\nu(F-yz)=1$, so (1) holds although $F$ is unclassified. Here $t$ started isolated. With the cone over $y,a,t$, both endpoints have base neighbors but restoration gives a classified $K_4$. These examples are from the [independent review](equality-review.md).

Fix an instance of Lemma 5 with the fewest vertices. Smaller instances must satisfy **all** its requirements to contradict minimality, including the requirement on the endpoints. Write $T$ for the base link at $y$ in $R$, $T^+$ for the same link in $F$, $S=V(T)$ and $r$ for the maximum matching size in $T$. The graph $T^+$ adds $t$ and its incident edges to $T$. Both links are bipartite. Let $L$ be the common base neighbors of $y,t$ in $R$. These are exactly the neighbors of $t$ in $T^+$.

Here is a replacement for the stronger packing flexibility of a graph attaining equality.

**Lemma 6.** Let $B$ be a near-tight cone contained in a proper subgraph of $G$. If no minimum cover of $B$ contains $vz$, then for any base edge $vt$ of $B$ a maximum packing can avoid $vz,vt$ simultaneously.

**Proof.** Put $h=\nu(B)$ and $J=B-vz-vt$. If $\nu(J)<h$ then $\tau(J)\le2h-2$. Since no minimum cover of $B$ contains $vz$, buying both edges back must give a cover larger than $2h-1$, so $\tau(J)\ge2h-2$. Thus $J$ is classified.

The only missing spoke of $J$ is $vz$. All base triangles in $J$ belong to disjoint base triangles of four-cliques of $J$. A restored base triangle $vta$ must have $ta$ in such a clique since $tz,az$ are present in $J$. There is at most one such $a$, since $v$ cannot see two vertices of that clique in $J$. Take a minimum cover of $J$ containing $ta$ if needed, and add $vz$. This gives a minimum cover of $B$ containing $vz$, a contradiction. $\square$

## 4. The matching number must increase on restoration

**Lemma 7.** The maximum matching size of $T^+$ is $r+1$.

**Proof.** Suppose it is $r$. For every maximum matching $M$ of $T$, put $B=R-y-M$ and $h=k-r$. Append $M$ at $y$ in $R$. In $F$ pay $M$, a minimum cover of $T^+$ at $y$, and $yz$. Then

$$
\nu(B)\le h,\qquad \tau(B)\ge 2k-2r-1=2h-1.
$$

Thus $\nu(B)=h$ and $B$ is classified or near-tight. If $B$ is near-tight, each $uv\in M$ satisfies

$$
\tau(B+uv)=2h,\qquad \nu(B+uv-uz)\le h. \tag{2}
$$

Indeed omitting the payment $uv$ when starting from a cover of $B+uv$ proves the first equality. For the second replace $yuv$ by $yuz$ when extending into $R$. The same holds with $u,v$ exchanged. Consequently if both endpoints have base neighbors in $B$, minimality forces $B+uv$ to be classified. We will also use

$$
\mu(T^+-M)=r \tag{3}
$$

when $B$ is near-tight, with $\mu$ denoting matching number. A smaller matching number gives a smaller vertex cover, saving a payment in the extension to $F$.

### 4.1. An unmatched base neighbor

Suppose $M$ misses $u\in S$. A packing of $B-uz$ extends by the matching triangles and $yuz$ in $R$. Hence $\nu(B-uz)\le h-1$. This excludes classified $B$, since a classified cone has a maximum packing consisting of its base triangles. Since $\tau(B)=2h-1$, deleting $uz$ must leave a classified graph $J$ with $\nu(J)=h-1$.

Thus the base edges of $B$ are those of disjoint triangles and edges from $u$ to at most one vertex of each triangle and to some otherwise isolated vertices. At least one of these latter neighbors exists. Otherwise on each affected four-clique choose a minimum cover containing the spoke of its neighbor of $u$. These covers would cover $B$ at cost $2h-2$. There are no new base triangles through $u$, since restoring $uz$ adds only triangles through $z$.

Only one vertex of $S$ can be missed by $M$. Indeed another such $u'$ would also have $B-u'z$ classified. Since $u,u'$ are nonadjacent by maximality of $M$, an edge from $u$ to an otherwise isolated vertex would persist in a triangle through $z$ in $B-u'z$ without lying in any four-clique there, impossible.

For each $ab\in M$, restoring $ab$ in $B$ creates only $abz$. Any common base neighbor other than $u$ would put $a,b$ in the same base triangle of $J$, while a common neighbor $u$ would give a triangle in $T$. By (2) no minimum cover of $B$ contains $az$ or $bz$. Yet $uz$ together with arbitrary minimum covers of the four-cliques of $J$ is a minimum cover of $B$. Thus no matched endpoint lies in a base triangle of $J$.

Suppose $u$ has a neighbor $a$ in $T$. Its matching edge $ab$ has $b$ nonadjacent to $u$. In the base graph of $B$, $a$ sees only $u$ and $b$ is isolated. Replace $ab$ by $ua$ in $M$ to leave $b$ unmatched. The new remainder is $B'=B-ua+ab$, so $B'-bz$ must be classified. If $u$ had another base neighbor in $B$, its edge would persist in a triangle through $z$ in $B'-bz$, yet $u$ would belong to no base triangle. This is impossible. Thus $ua$ is an isolated edge of the base graph of $B$. We can use $az$ in place of $uz$ in its minimum cover, contradicting (2).

Hence $u$ is isolated in $T$. All matched endpoints are also isolated in the base graph of $B$, as they are neither in a base triangle nor adjacent to $u$. No such endpoint can be in $L$ and adding $tu$ to $T$ would increase its matching number. Thus $L$ is empty. By (3) we get $r=0$, so $S=\lbrace u\rbrace$. The edge $yt$ restores only $ytz$. The vertex $t$ has a base neighbor in $R$ and does not see $u$, so $t$ belongs to a base triangle of $J$. Take a minimum cover of $B$ containing $uz$ and $tz$. This also covers $F$, since the only triangles at $y$ are $yuz,ytz$, contradicting (1).

### 4.2. A perfect matching with classified remainder

We now know $M$ is perfect. Since $y$ has a base neighbor, $r\ge1$. First suppose $B$ is classified. If $w\in L$, write $wu\in M$. In $R^\ast$ replace $ywu$ by $ywt$ in the extension and also append $wuz$. A maximum packing of $B$ can avoid the required $wt,wz,uz$. Indeed $w,t$ belong to a common four-clique, and $u$ lies outside it since $wu$ is absent. The first two edges can be avoided by the face opposite $w$, and the spoke of $u$ can be avoided separately. This gives $k+1$ triangles, contrary to (1).

Thus $L$ is empty. Each base triangle of $B$ has at most two vertices in $S$ since $T$ is bipartite. Choose minimum covers of its four-cliques paying all edges induced by $S$ in $B$. Together with $M$ and $yz$ this covers $F$ at cost $2h+r+1$. Hence $2k=2h+2r$ forces $r=1$. Write $M=\lbrace uv\rbrace$. If both endpoints were isolated in the base graph of $B$, then $R$ would be classified, contrary to (1). Say $u$ belongs to a base triangle of $B$. Also $t$ has a base neighbor in $B$, so it too lies in a base triangle, different from that of $u$ since $L$ is empty. Take a minimum cover of $B$ containing $uz,tz$, and add $yv$. This meets $yuv,yuz,yvz,ytz$ and $uvz$, the only possible extra triangles since $u,v$ lie in different base components. Its cost is $2h+1<2k$, impossible.

### 4.3. A perfect matching with near-tight remainder

Suppose $B$ is near-tight. By (3) at most one vertex of $S$ is isolated in the base graph of $B$. Indeed every edge of $T^+-M$ belongs to $B$, and a matching of size $r$ on the $2r+1$ vertices misses only one vertex.

Suppose $uv\in M$ has both endpoints nonisolated in the base graph of $B$. By (2) and minimality $B+uv$ is classified. Thus the base graph of $B$ consists of disjoint triangles, isolated vertices and one path $uav$ of length two. A minimum cover of $B$ uses $az$ on the path and arbitrary minimum covers on the four-cliques. If there is another matching edge, at least one of its endpoints is nonisolated. It is either $a$ or in a base triangle. Restoring that edge creates only the triangle through $z$, since the only missing pair with a common base neighbor is $uv$. A minimum cover containing the spoke of its nonisolated endpoint already hits it, contradicting (2). Hence $r=1$. Now (3) forces $t$ adjacent to $u$ or $v$ in $B$, so $t=a$. But $y,u,v,t$ would form a four-clique in the base graph of $F$, impossible.

Therefore every matching edge has an isolated endpoint. Since there is at most one such endpoint and $r\ge1$, again $M=\lbrace uv\rbrace$, where $u$ is isolated in the base graph of $B$. By (3) the edge $tv$ exists. Restoring $uv$ creates just $uvz$, so (2) excludes $vz$ from every minimum cover of $B$. By Lemma 6 take a maximum packing of $B$ avoiding $vz,vt$. It also avoids $uz$ since $u$ has no base neighbor. Append $yvt,uvz$ in $R^\ast$ to get $k+1$ triangles. This final contradiction proves Lemma 7. $\square$

## 5. The matching number increases

Let $W$ consist of those $w\in L$ some maximum matching in $T$ can leave unmatched. This set is nonempty by Lemma 7. Fix $w\in W$ and such a matching $M$. Put

$$
B=R-y-M-wt,\qquad h=k-r-1,\qquad D=B+wt.
$$

Use $M$ and $wt$ at $y$ in $R^\ast$, where $yz$ is absent. The cover extension costs $2r+2$ by the bipartite vertex cover of $T^+$. Since $\tau(R^\ast)\ge2k-1$ by (1), we obtain

$$
\nu(B)\le h,\qquad \tau(B)\ge2h-1.
$$

Thus $\nu(B)=h$. Also $D$ is unclassified. Otherwise each of its base triangles has at most two vertices in $S\cup\lbrace t\rbrace$ since $T^+$ is bipartite. A minimum cover of $D$ could include all edges it induces on these vertices. Here the cover bound needed for $D$ is $\tau(D)\le \tau(B)+1\le 2h+1$. If $D$ is classified its cover number is even and at most $2h$. Adding $M$ and $yz$ would cover $F$ at cost at most $2h+r+1<2k$.

**Lemma 8.** The graph $B$ is near-tight.

**Proof.** Suppose $B$ is classified. Then $w,t$ lie in different base components of $B$, so the only extra triangle of $D$ is $wtz$. We can take a minimum cover of $B$ meeting every edge of $T-M$, since each base triangle has at most two vertices in $S$. If $t$ is in a base triangle of $B$, we can at the same time choose $tz$, since no two vertices of $S$ can be on that base triangle with $t$ by bipartiteness of $T^+$. Thus in this case adding $M$ and $yz$ covers $R$, of cost at most $2h+r+1$. If $t$ is isolated in the base graph of $B$, adding $M,yz,wt$ instead covers even $F$, since $ytw$ is the only base triangle added in passing from $R$ to $F$. Indeed a further common neighbor of $y,t$ in the base of $R$ would still be adjacent to $t$ in $B$, because $t$ is outside $S$. It costs at most $2h+r+2$. In either case (1) forces $r=0$.

In fact $w$ must be the only unmatched vertex of $S$. Otherwise take all base triangles of $B$, append $M$ at $y$, then $yuz$ at another unmatched vertex $u$ and $wtz$. All edges are disjoint and this gives $k+1$ triangles in $R$. Thus with $r=0$ we have $S=\lbrace w\rbrace$.

If $w$ belongs to a base triangle of $B$, choosing $wz$ in a minimum cover of $B$ covers $R$ with no further payments, contradicting $\tau(R)=2h+1$. If $t$ belongs to a base triangle of $B$, choosing $tz$ and adding $yw$ covers $F$ with $2h+1$ edges, also impossible. If both are isolated, $F$ is classified since the new base component is just $ywt$. This contradiction proves the lemma. $\square$

**Lemma 9.** Every $w\in W$ has only $y,t$ as base neighbors in $R$.

**Proof.** In the exact comparison leading to Lemma 8, the minimum cover of $T^+$ at $y$ meets every triangle there in $R^\ast$. Omitting the payment $wt$ when using a cover of $D$ gives $\tau(D)=2h$, since $\tau(B)=2h-1$. Also $\nu(D-wz)\le h$, since the matching triangles and $ywz$ extend any packing there to $R$. Together these give (1) at $wt$ with smaller cone $B$ and unclassified restoration $D$.

If $t$ were isolated in the base graph of $B$, then $w$ would be its only base neighbor in $R$. Buy $M$, a minimum vertex cover of $T$ at $y$, and $yz,wt$ in addition to a minimum cover of $B$. This covers even $F$ at cost $2h-1+2r+2=2k-1$, impossible. Thus $t$ is nonisolated. By minimality $w$ must be isolated in the base graph of $B$. Since $M$ misses $w$, its only base neighbors in $R$ are $y,t$. $\square$

Two vertices $w_1,w_2$ in $W$ would allow packing $yw_1z,tw_2z$ in $R$, paying $yz,tz$ and deleting both vertices and those two edges. Indeed $yt$ is absent there so every triangle through either deleted vertex meets the payments by Lemma 9. The remainder has packing number at most $k-2$, giving a cover of $R$ of size at most $2k-2$. Hence $W=\lbrace w\rbrace$.

Use a bipartition of $T^+$ putting $t$ on the second side. There is a minimum vertex cover of $T$ containing every member of the first side that is matched in every maximum matching. This is the alternating path argument in [Lemma 6 of the marking proof](marking.md). Start at the unmatched vertices on that side, follow nonmatching edges out and matching edges back. Reached first-side vertices can be exposed by toggling paths, and the unreached first-side vertices together with reached second-side vertices form a minimum cover. It follows that the chosen cover includes $L\setminus\lbrace w\rbrace$.

Pay for this cover at $y$, buy $M$, and add $yz,wt$. In addition to covering every triangle lost from $R$ to $B$, these payments meet every triangle restored by $yt$. The only restored base triangle possibly missed by the payments at $y$ is $ywt$. The total with a minimum cover of $B$ is $2h-1+2r+2=2k-1$, contradicting (1). This proves Theorem 1.

## 6. The extra deletion

**Proof of Corollary 2.** First remove only the specified edge or the three edges of the specified triangle, leaving $Y$ with $Y-z$ locally bipartite. Apply Theorem 1. If $Y$ is unclassified, add back the deleted edges to its cover. In the triangle case append that triangle to the packing as well. The strict saving of one is exactly what is required.

Suppose $Y$ is classified. For a single restored edge, if no new triangle appears there is nothing to do. Otherwise its two other edges can be avoided in a maximum packing of $Y$. Each four-clique can avoid two incident edges by taking the opposite face. Append the new triangle and pay the restored edge.

For a restored triangle $T$, its three vertices are pairwise nonadjacent in $Y$. If two of its edges have pages with distinct outside tips, append the two pages to a maximum packing of $Y$ avoiding their old edges. As in Lemma 3 each four-clique has at most one vertex of $T$ and can use the face opposite it. Pay all three restored edges. Otherwise either just one edge of $T$ pays for all pages and $T$, or all pages have a single common tip. In the latter case two opposite edges in the resulting four-clique suffice. In both cases append $T$ itself. This proves the corollary. $\square$

The unrestricted conjecture remains open. The comparison in Sections 4–5 uses a bipartite link at each distinguished endpoint in a smaller cone. It does not address arbitrary odd cycles in those links.

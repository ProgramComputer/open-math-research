# Switching to a link that becomes bipartite after deletion

[Independently reviewed](activation-review.md) extension of the [marking argument](marking.md) for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). 26 December 2026. No formal verification or priority claim.

## 1. Another test with one exceptional vertex

For a finite simple graph $G$, let $\nu(G)$ be the largest size of a packing of edge-disjoint triangles and $\tau(G)$ the minimum number of edges meeting all triangles. The link of $u$ is the graph induced by its neighbors. We use the terminology and the numbered lemmas of the [marking argument](marking.md), with $H=G-z$. A triangle in $H$ is a base triangle. A spoke at $u$ is the edge $uz$.

**Theorem 1.** Suppose that some $z$ has the following property. For every edge $uv$ of $H$ whose two endpoints have nonbipartite links in $H$, and every common neighbor $x$ of $u,v$ in $H$, **both** links at $u,v$ in $H-x$ are bipartite. Then $\tau(G)\le2\nu(G)$.

This permits base triangles with just one initially bipartite link and even base triangles with none. For example, it applies whenever the links in $H$ are cycles, of either parity. Four-cliques in $H$ are allowed as well. The main point is that the matching reduction at $x$ only needs the next bipartite link after $x$ has already gone. We first force enough spokes for that later reduction.

## 2. A small common neighborhood

Call a vertex of $H$ initially active if its link in $H$ is bipartite. A bad edge has neither endpoint initially active.

**Lemma A.** Every bad edge $uv$ has at most two common neighbors in $H$.

**Proof.** Let $S$ be the set of common neighbors, the neighborhood of $v$ in the link at $u$. By hypothesis every odd cycle in this link passes through every member of $S$. Take a shortest odd cycle $C$. It has no chord, since a chord would give a shorter odd cycle. If $v$ lies on $C$ it has just two neighbors there. If $v$ is outside $C$ and $|S|\ge3$, divide $C$ into arcs between consecutive members of $S$. At least one arc has odd length. Together with the two edges to $v$ this gives an odd cycle missing another member of $S$, impossible. $\square$

We use a local observation from the matching reduction. In a first failure of Tuza's inequality, if $u$ has a neighbor $x$ whose removal makes the link of $u$ bipartite, then each common neighbor $v$ of $u,x$ has degree at least two in this reduced link. In fact every maximum matching $M$ there covers $v$. Otherwise pack the matching at $u$ and add $uvx$, then pay $ux,vx$ together with $M$ and the edges from $u$ to a minimum vertex cover of the reduced link. Deleting $u,M,vx$ gives a reduction at cost twice the number of appended triangles. If $v$ had degree one, its edge would be forced in every maximum matching. Removing $M$ would lower the matching number. Paying $M$, $ux$ and the edges from $u$ to a minimum vertex cover of the reduced link minus $M$ would again give such a reduction.

The theorem's hypothesis passes to subgraphs retaining $z$, since losing edges cannot create an odd cycle. If a first failure contained in $G$ did not contain $z$, it would have no vertex with bipartite link by the ordinary matching reduction. The condition on bad edges would hold directly in this first failure. Every edge $uv$ would lie in a triangle $uvx$, and deleting $x$ would make the link at $u$ bipartite. The local observation forces at least three common neighbors of $u,v$, contradicting Lemma A. Thus it suffices to exclude a first failure retaining $z$. Use $G,H$ henceforth for that first failure and its deletion.

**Lemma B.** In this first failure $z$ is universal.

**Proof.** All initially active vertices see $z$ by Lemma 2 of the marking argument. If $u$ is incident with a bad edge $uv$ and misses $z$, its link in $G$ is its link in $H$. Each edge of $G$ is in at least two triangles, so $uv$ has a common neighbor $x$ in $H$. The link at $u$ becomes bipartite on deleting $x$. As above the local observation contradicts Lemma A. This settles all endpoints of bad edges.

If $t$ still misses $z$, then $t$ is initially inactive but every neighbor of $t$ in $H$ is initially active. Choose any such neighbor $x$. A base triangle containing $xt$ exists. Take a maximum matching in the base link at $x$ covering $t$. Its partner is initially active. Lemma 2 gives the three equalities (1) of the marking argument. Apply the fixed-target descent of Lemma 3 there. Every later partner of $t$ is initially active as well, since it is a neighbor of $t$ in $H$. Thus the whole descent applies and gives a contradiction. $\square$

There must be an initially active vertex. Otherwise all base edges are bad and each vertex of any link in $H$ has degree at most two by Lemma A. Take a vertex $x$ of $H$ and an odd cycle in its link. This cycle is the entire link, since deleting any base neighbor of $x$ must make its link bipartite. Indeed a base edge to such a neighbor lies in a base triangle. Apply the hypothesis to the other edge of that triangle incident with $x$. The full link at $x$ consists of this odd cycle and $z$ joined to the entire cycle. Match one cycle vertex $y$ to $z$ and take a perfect matching on the remaining path of $2q$ vertices. After deleting these matching edges, the two vertices $y,z$ and one endpoint of each of the $q-1$ remaining path edges form a vertex cover. This costs $q+1$, exactly the matching size, so the matching reduction is impossible in a first failure.

## 3. Links available after a deletion

In a subgraph with surviving base vertex set $S$, a vertex is available if it has bipartite link in the induced graph $H[S]$. This depends only on the vertex set and is therefore valid both before and after restoration of a missing edge. Availability persists on further restrictions retaining the vertex.

Consider any base triangle $yuv$ on $S$.

1. If $v$ is initially inactive then $u$ is available after deleting $y$. Indeed either $u$ is initially active or $uv$ is bad and the hypothesis applies.
2. At least one of $u,v$ is available after deleting $y$, by rule 1 or by initial activity of both.
3. If $u$ is unavailable after deleting $y$, then $v$ is initially active by rule 1.

Use the same three equalities as in the marking argument,

$$
\tau(R)=2\nu(R),\qquad \tau(R+yt)=2\nu(R)+1,\qquad
\nu(R+yt-yz)=\nu(R). \tag{1}
$$

Require that $R+yt$ is a proper subgraph of $G$ containing $z$, with $y$ available. For the fixed-target descent let $t$ be initially inactive and let $zt$ be the only missing spoke. Such an instance is impossible. Indeed a base triangle through $yt$ is necessary since restoration raises the cover number. For any maximum matching in the augmented base link at $y$ covering $t$, the partner of $t$ is available **after** deleting $y$ by rule 1. Its spoke exists. The proof of Lemma 3 of the marking argument therefore transfers (1) to this partner with the same target $t$ and the same missing spoke, on fewer vertices. This descent does not need $t$ itself to stay unavailable.

## 4. Comparison of the two matchings

For the main minimization use (1) with **all** surviving spokes present and with at least one base triangle at $y$ after restoration. An initial instance exists. At an initially active $x$ all base neighbors see $z$. Its base link has a perfect matching $M$ and minimum degree at least two as at the beginning of Section 3 of the marking argument. There is a base neighbor since $xz$ belongs to at least two triangles. Take $yt\in M$ with $y$ available after deleting $x$, using rule 2. Lemma 2 there gives (1) in $R=G-x-M$. Its packing switch only needs $yz$ to be present.

If $y$ was initially active, the degree observation at $y$ with exceptional neighbor $z$ gives a second base triangle through $yt$ besides $xyt$. If $y$ was initially inactive, its original link in $H$ had an odd cycle, hence an edge after deleting $x$. Thus there is a base triangle through $y$ avoiding $x$. In either case this triangle persists in $R+yt$. No other matching edge touches $y$ or $t$. If the edge opposite $y$ in that triangle were in $M$, its endpoints, $x,y$ would form a four-clique in $H$ containing the initially active $x$, impossible.

Now minimize the vertex count. The endpoint argument in Section 3 of the marking argument applies whenever the distinguished endpoint is available on the smaller vertex set, since all spokes are present. The rest of the proof uses Lemmas 5–8 there, with the following changes to the times at which availability is required.

* In Lemma 5, (1) and the endpoint argument apply at every matched endpoint available after deleting $y$. By rule 2 every edge of $T_y$, matched or otherwise, has an endpoint available after that deletion. Once the matching is perfect the same proof shows that no other edge of $T_y$ remains. The packing switches only need the corresponding spokes.
* Recall that $W_y$ consists of the common base neighbors missed by some maximum matching of $T_y$. In Lemma 6 use the endpoint argument for $w\in W_y$ whenever $w$ is available after deleting $y$. As there, some $w\in W_y$ must be unavailable after the deletion. Rule 3 puts $t$ among the initially active vertices. Thus its augmented link is bipartite. The two links still share no edge, since a shared edge would make a four-clique with $y,t$ in $H[S]$, contradicting availability of $y$.
* In Lemma 7 take $w$ unavailable after deleting $y$, so in particular initially inactive. Its partner $u$ at $t$ is available after deleting $t$ by rule 1 and remains so after deleting both centers. The same matching and cover estimates give (1) at $uw$ with only $zw$ missing. The fixed-target descent in Section 3 above excludes this case.
* In Lemma 8 the smaller instances from $N$ apply at every endpoint available after deleting both centers. If the common $w$ is available after deleting $y$, use Lemma 6 as above. Otherwise $w$ is initially inactive and every neighbor of $w$ in $T_t$ is available after deleting $t$ by rule 1. This proves that $w$ is isolated in $T_t$ exactly as there. Every edge of $T_t$ has at least one endpoint available after deleting both centers by rule 2. This label is independent of the choice of $N$. The star argument and final cover now give the contradiction without further changes.

This proves Theorem 1. The unrestricted case remains open. If two initially inactive vertices have a common neighbor whose deletion leaves one of their links nonbipartite, the required switch need no longer be available.

## 5. A separation example

Take two independent sets $U,V$ each of size two. Join them completely. For each $A\in\lbrace U,V\rbrace$ add three disjoint independent sets $A',L_A,R_A$ of sizes $m-1,m,m$ respectively, with $m\ge3$. Form a complete tripartite graph on $A\cup A',L_A,R_A$. Add two nonadjacent vertices $x,y$, both adjacent to all of $U,U',V,V'$. Join $x$ to each $L_A$ and $y$ to each $R_A$. This defines $H$ with no further edges. Join $z$ to all of $H$.

In $H$ the link at each member of $U$ is the blow-up of a five-cycle with parts $V,\lbrace x\rbrace,L_U,R_U,\lbrace y\rbrace$ in that cyclic order. The same holds with $U,V$ exchanged. All other links in $H$ are bipartite. At $x$ the two parts are $U\cup U'\cup L_V$ and $V\cup V'\cup L_U$, and similarly at $y$. At each vertex of $A'$ the two parts are $L_A\cup\lbrace y\rbrace$ and $R_A\cup\lbrace x\rbrace$. At a vertex of $L_A$ the two parts are $A\cup A'$ and $R_A\cup\lbrace x\rbrace$, and likewise at $R_A$. Thus the only bad edges join $U$ to $V$. Their only common neighbors are $x,y$, and deletion of either breaks the five-cycles as required by Theorem 1.

The marking test marks every vertex. Indeed the initial marks $U,V$ force $x,y$. These marks force $L_A,R_A$ using a member of $A$, then $A'$ is forced as well. A different choice of exceptional vertex removes one vertex of $H$ and keeps $z$. Every remaining base vertex still occurs in a triangle of the remaining $H$, as is seen from the complete tripartite graphs and the edges at $x,y$. Thus every vertex including $z$ has a triangle in its link after that deletion. This rules out starting the earlier group deletion for any choice of exception.

Also $G$ needs at least five vertex colors. A three-coloring of $H$ would make all three parts of each complete tripartite graph monochromatic. Then $x$ must have the color of $R_A$ and $y$ the color of $L_A$ for both choices of $A$. This forces the adjacent sets $U,V$ to have the same color. Adding the universal vertex raises the chromatic number by one.

For $m=4$ the example also resists the local matching reduction with the endpoint criterion of [Eriksson, Definition 2.3](https://airr.science/papers/ARR-2026-0A6X7NTV5C944BBB/versions/v1/ARR-2026-0A6X7NTV5C944BBB-v1.pdf#page=4), also stated by [Shi, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269). For a nonempty matching $M$ in a link $L$ this criterion seeks a set $C$ of at most $|M|$ vertices covering the edges of $L-M$ that touch endpoints of $M$. Each endpoint outside $C$ must be isolated or belong to an isolated edge in $L-C$. Consequently at least $2|M|-|C|\ge |C|$ such vertices are necessary. The empty $C$ is impossible by minimum degree at least two.

The [optional check](activation-test.py) enumerates all remaining profiles of $C$ by counts in the independent sets. Vertices in each set have identical neighbors, so counts suffice. Every profile has fewer than $|C|$ eligible vertices. This check is only for the distinction between the tests. The theorem does not depend on the computation.

Run with standard Python 3 and assertions enabled in this directory.

```sh
python3 -B activation-test.py
```

Expected output is `vertices 29 link classes 11 nonempty cover profiles 376949`.

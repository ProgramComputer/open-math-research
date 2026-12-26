# The price of every triangle

Proposed consequence for a smallest exceptional graph $W$, 26 December 2026. Use the setting of [the two-edge avoidance theorem](no-blocking-pair.md) and let $h=\nu(W)$.

**Theorem 1.** Every triangle $T$ of $W$ satisfies

$$
\nu(W-E(T))=h-1,\qquad \tau(W-E(T))=2h-4.
$$

Thus each triangle occurs in some maximum packing, and all three of its edges occur together in some minimum cover. In particular each edge has multiplicity at least two. In any four-clique the edges of multiplicity two form a matching.

The last two conclusions have the same form as [Shi's Lemma 2.1 for a first failure](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L167-L212). The graph here is already one below equality, so one must rule out a near-tight smaller graph as well as a classified one.

**Proof.** Put $F=W-E(T)$. Appending $T$ bounds $\nu(F)$ by $h-1$. Since $\tau(F)\ge2h-4$ and $F$ is not classified by [the three-deletion theorem](removal.md), we have $\nu(F)=h-1$ with $\tau(F)\in\lbrace 2h-4,2h-3\rbrace$.

Suppose $F$ is near-tight. No triangle of $F$ can be in an isolated unit. Indeed such a clique misses at least two vertices of $T$, and each of these can see at most one vertex of the clique in $F$. On restoring $T$ the unit would gain at most two exposed edges, contradicting [the exposure restriction](exposure.md). Thus $F$ has just one triangle component $P$.

If $F$ has an unavoidable edge $g$, then $F-g$ is classified by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). There is a unit $U$ of $F-g$ since $h\ge3$. It has just one exposure in $F$. Indeed it is not isolated there and a vertex outside $U$ has at most one neighbor in it in $F-g$. Write $g=ab$ with $a\in U$, $b$ outside, and let $p$ be the unique neighbor of $b$ in $U$ in $F-g$. The old exposure is $ap$.

The unit must contain a vertex $t\in T$, since otherwise there are no new exposures on restoring $T$. Every further exposure touches $t$. If $t\in\lbrace a,p\rbrace$, the exposures are confined to a star. This is impossible in a four-clique. For a five-clique they must meet every vertex by [the small component theorem](small-components.md), since a completely unexposed vertex has a complete link component of order four. If $b\notin T$, the new exposures touch at most two more vertices, one for each other vertex of $T$. If $b\in T$, restoring $T$ through $b$ reaches only $a,p$ in the unit, with at most one more vertex reached through the other outside vertex of $T$. Neither case meets all five vertices.

Thus $a,p,t$ are distinct. For a four-clique let $z$ be its remaining vertex. The only triangles of $F$ at $z$ belong to $U$. In fact no other unit through $a$ can contain $z$, and no unit through $b$ can contain it since $bz$ is absent. All units in $F-g$ must touch $a$ or $b$, or they would be isolated in $F$. Since $z$ is outside $T$, any further edge incident to $z$ needs a triangle restored through an edge of $T$, so any further neighbor lies on $T$. In $W$ the degree of $z$ is at least five, so it must see both other vertices of $T$ outside $U$. These are distinct from $b$. Each has only this one neighbor $z$ in $U$ in $F$, so only $tz$ is newly exposed, too few.

In a five-clique all five vertices must meet exposures. Thus $b\notin T$, since otherwise only $a,p,t$ and one additional vertex could be reached. Hence the two vertices of $U$ outside $a,p,t$, say $z,w$, must be reached by the two vertices of $T$ outside $U$, respectively. The entire exposure set is $ap,tz,tw$. These edges are all in a single minimum cover of the five-clique, given by the pair $a,p$ and the triple $t,z,w$.

This last configuration is impossible by the same proof as [Corollary 2 of the exposure restriction](exposure.md). For clarity, retain just $ap$ and remove every other edge of $U$. A maximum packing in $U$ may avoid $ap$, and the stated minimum cover contains $ap$ and pays all lost external triangles as well. The remaining graph cannot be classified since a four-clique of $U$ avoiding $ap$ could then be added for rank $h-1$. Thus it is near-tight, $ap$ is in no minimum cover, and if the rank is one short then every maximum-rank collection must use $ap$. The argument in the last two sections of [the exposure proof](exposure.md) excludes this for a single retained edge. This finishes the unavoidable case.

We may now use minimality and the list in Lemma 5 of [the core reduction](bipartite-core.md). The support $P$ has diameter two, and $F$ induces exactly $P$ on its vertices. Every vertex outside $P$ belongs to $T$, since otherwise all edges of its link are among the three deleted edges, contrary to the small component theorem. Such a vertex sees an independent set of $P$ in $F$, so if $\alpha(P)\le2$ it has degree at most four in $W$. Nor can all three vertices of $T$ lie in $P$ in that case, since they are independent in $F$.

The only remaining possibility is a central four-clique with attachments. Let $U$ be an attached unit and call its vertices off the attachment edge private. At most one vertex of $U$ belongs to $T$. Every private vertex outside $T$ has fewer than five neighbors in $P$ and needs at least one neighbor outside $P$. These extra neighbors are in $T$. Any one outside vertex sees at most one private vertex of $U$, since it sees an independent set of $P$. In a five-clique at least two private vertices therefore need distinct neighbors outside $P$. In a four-clique at least one needs two such neighbors. It follows that at least two vertices of $T$ lie outside $P$.

If all three are outside, every private vertex seeing one of them must see a second. Indeed its edge to that vertex lies on a triangle in $W$, which must use an edge of $T$. This requires at least four outside neighbors across the private vertices of any attachment, impossible. Thus exactly two are outside. Every attachment must contain the third vertex of $T$ as a private vertex, since otherwise two private vertices of a four-clique would need two extra neighbors each, or three private vertices of a five-clique would each need one. This permits only one attachment, in which case $\alpha(P)\le2$, already excluded.

We conclude that $\tau(F)=2h-4$. Add the three edges of $T$ to a minimum cover of $F$ to obtain a minimum cover of $W$. Each must be needed for a triangle outside $T$. If two incident edges in a four-clique have multiplicity two, take the face containing both as $T$. Their only other triangles share the edge to the fourth vertex from their common endpoint. Paying this shared edge instead of both saves one and the third edge still covers $T$, impossible. The packing assertion follows by adjoining $T$ to a maximum packing of $F$. $\square$

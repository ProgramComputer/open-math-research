# Strictness when deleting the matching kills all link triangles

Proposed continuation for a smallest exceptional graph $W$, using [the weak endpoint bound](weak-endpoint.md). Write $h=\nu(W)$.

**Theorem 1.** Let $J$ be a component of the link at $y$ in $W$. Let $M$ be any nonempty matching in $J$ such that $J-M$ is triangle-free. The graph of edges in $J-M$ touching $V(M)$ has vertex cover number strictly larger than $|M|$.

In particular **every** nonempty matching in a triangle-free link component satisfies [Shi's strict endpoint condition](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L271), even if it is not maximum. The hypothesis also allows $J$ itself to have triangles. When they are present, some vertices can lose all their triangles during the reduction. We first locate the matching partners of such vertices and then exclude the resulting configurations.

## 1. The support of the remainder

Put $A=V(J)$, $X=V(M)$ and $m=|M|$. Assume there is a vertex cover of the indicated edges of size at most $m$. Remove $M$ and the spokes from $y$ to $X$ to form $B$. As in [the weak endpoint proof](weak-endpoint.md), we have $\nu(B)=h-m$ and $B$ is classified or near-tight. The weak endpoint bound applies to matchings in any link of $W$, and rules out triangle-free $B$ by Lemma 2 there.

Let $P$ be the triangle support of $B$. Use the degree bound five from [the small component theorem](small-components.md) and the multiplicity statements of [the triangle deficit theorem](triangle-deficit.md). Every vertex except possibly $y$ outside $A$ retains all its incident edges on the support $P$. In fact an edge not at $y$ with at most one endpoint in $A$ can lose at most one triangle using $M$, and cannot lose one via $y$, since the link component $J$ has no edges to other components. Spokes at $y$ to other link components keep all their triangles. Thus vertices outside $A\cup\lbrace y\rbrace$ have degree at least five in $P$.

Every clique of $B$ has at most two vertices of $A$, since $B[A]=J-M$ is triangle-free. No clique of order at least four in $B$ can contain both $y$ and a vertex of $A$. Otherwise the remaining vertices of the clique would also belong to $A$ and give a triangle there.

There is no isolated unit $U$ in $B$. If $y$ belongs to $U$, no new exposure occurs, since $U$ then misses $A$ entirely. Otherwise restoring the center spokes can expose at most one edge between the two possible members of $A$ in $U$. At most two further exposures can come through the matching, one per matched member of $A$ in $U$, since its mate sees at most one vertex of $U$ in $B$. Thus there are at most three exposures and they meet at most four vertices. For a four-clique this contradicts the matching condition on edges of multiplicity two. For a five-clique it gives an unexposed vertex, hence a complete link component of order four, also impossible.

Consequently $B$ is near-tight and $P$ is its unique triangle component.

## 2. An unavoidable edge cannot be inside the link

Suppose $g$ is unavoidable in $B$. By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $F=B-g$ is classified and some page through $g$ is free, meaning its other two edges are on no triangle of $F$. Write $g=uv$.

Each unit of $F$ must meet some page in an edge, since otherwise it would be an isolated unit in $B$. A unit $U$ containing $u$ therefore has an exposure $up$ through a page $uvp$. It is the only one, since $v$ sees at most one vertex of $U$ in $F$. All vertices of $U$ off $up$ have no other triangles in $B$ except those of $U$. In fact another unit through $u$ cannot share another vertex, and a unit through $v$ can share only $p$. Similarly the tip of any free page lies in no unit and has degree two in $P$.

The vertices off $up$ have degree at most four in $P$, so all are in $A$ or equal to $y$. There are at least two such vertices, and we already excluded a clique containing both $y$ and a vertex in $A$. Thus the unit is a four-clique with both these vertices in $A$ and $u,p$ outside $A$.

If both endpoints of $g$ belong to $A$, no unit is therefore possible, and every free tip must be $y$. Indeed a tip in $A$ would give a triangle of $J-M$, and any vertex outside $A\cup\lbrace y\rbrace$ has degree at least five in $P$. Thus $P$ is just the triangle $yuv$. The edge $uv$ is then the only edge of $J$ with both ends outside $X$. We can enlarge $M$ by $uv$ while keeping the original cover of size at most $m$ for the edges touching the enlarged matching. This violates [the weak endpoint bound](weak-endpoint.md).

In particular any one edge of $B[A]$ can be avoided in a maximum packing of $B$.

## 3. Vertices that lose every old triangle

Here $P[A]$ is the subgraph of the triangle support $P$ induced by $A\cap V(P)$.

**Lemma 2.** If $z\in A$ lies outside $P$, then it is matched by $M$ to a vertex $w$ with at least two distinct neighbors in $P[A]$.

**Proof.** Apart from $y$, all neighbors of $z$ belong to $A$ by Section 1. The link at $z$ is therefore a cone with center $y$. Every triangle at $z$ avoiding $y$ uses a member of $M$ since $z$ is outside $P$. If $z$ is unmatched, the graph beneath the cone is a matching, necessarily perfect by the multiplicity bound on edges at $z$. It has at least two edges since the link has order at least five. Removing this matching leaves a star, contradicting the weak endpoint bound at $z$.

Let $zw\in M$. Put $Z=N_W(z)\setminus\lbrace y,w\rbrace$. The edges in $Z$ form a matching $I\subseteq M$, and each vertex of $Z$ off this matching sees $w$. We have $|Z|\ge3$. If $|I|\ge2$, the matching consisting of $I$ and $yw$ leaves a graph covered by $y,w$, violating the weak endpoint bound. If $I$ has just one edge, there is exactly one further vertex in $Z$. Otherwise we could augment $I$ by matching $y,w$ to two such further vertices, again leaving a graph covered by $y,w$.

We give a local observation for these cases. Suppose $x\in Z$ sees $w$, so $zwx$ is an option on $zw$. Suppose also that $x$ is matched by $M$ to $x'$ and $wx'$ is present in $B$. If both $wx,wx'$ are off $P$, then every other option on $zw$ off $y$ must have tip $x'$. Indeed for another tip $t\notin\lbrace x,x'\rbrace$ we could replace the triangles through $y$ on $zw,xx'$ by

$$
zwt,\qquad xx'w,\qquad yzx.
$$

The old edges $zt,zx$ are off $P$, as are $wx,wx'$. Only $wt$ may need avoidance in $B$, possible by Section 2. These triangles and the rest of the matching through $y$ would augment the packing. Here the observation concerns an option on $xx'$ through $w$, which requires $wx,wx'$.

If $I$ is empty, every $x\in Z$ sees $w$. For each such $x$ at least one of $wx,wx'$ belongs to $P$, counting the latter only if $x$ is matched. In fact $zx$ has just the two triangles through $y,w$, so its adjacent edge $wx$ in the four-clique on $y,z,w,x$ has another triangle by the multiplicity-two restriction. If $wx$ is off $P$, this triangle must be through the matching partner $x'$ of $x$. The local observation forces $wx'$ onto $P$, since there is another option on $zw$ with tip outside $\lbrace x,x'\rbrace$. The different $x$ give different neighbors of $w$ in $P[A]$, because no two vertices of $Z$ are matched to one another.

Suppose $I$ consists of the edge $ab$, with third vertex $c$ in $Z$. We know $wc$ is present. Also $w$ sees at least one of $a,b$, say $a$. Otherwise $za,zb$ would both have multiplicity two in the four-clique on $y,z,a,b$. We claim $wa$ lies on $P$. If not, replace the two triangles at $y$ on $zw,ab$ by $zwc,abz,ywa$. The old edges $za,zb,zc,wa$ are off $P$ and $wc$ may be avoided by Section 2, giving an augmentation. Finally $zc$ has multiplicity two so $wc$ or the edge from $w$ to the matching partner of $c$ lies on $P$, by the same local observation, using the tip $a$ for $zw$. This gives a neighbor different from $a$, proving the lemma. $\square$

## 4. Excluding the unavoidable edge

Continue with the notation of Section 2. Suppose first that $F$ has a unit. Its exposure $up$ forces $p$ to belong to a unit through $v$ as well. Otherwise $p$ would have only its three neighbors in $U$ and $v$ on $P$, too few since $p$ lies outside $A$ and cannot be $y$ in a clique with vertices of $A$. Thus both $u,v$ lie outside $A$, and $P[A]$ consists of disjoint private pairs in the units and isolated free tips. Every free tip lies in $A$ by its degree, since it cannot be $y$ here. Both endpoints of $g$ lie in units containing vertices of $A$, so neither can be a neighbor of $y$ outside $A$.

By Lemma 2 no vertex of $A$ lies outside $P$. A free tip cannot have an edge of $B$ to any other vertex of $A$, since that vertex also sees $u$ or $v$ in $B$. Such an edge would give a triangle on a free side, impossible. Thus its degree in $W$ is at most four, counting $u,v$, the spoke to $y$, and a matching edge. This contradicts the degree bound.

If $F$ has no unit, $P$ is a book on $g$ with every other support vertex a free tip. If $y$ is a tip then the endpoints lie in the same component of its link, so they are either both in $A$ or both outside. Suppose neither endpoint belongs to $A$. Then $P[A]$ is independent. In this case Lemma 2 again puts all of $A$ in $P$ and no two free tips can be adjacent in $B$. Since $M$ is nonempty, there is a tip in $A$, again of degree at most four.

We are left with exactly one endpoint $v$ in $A$. Every tip then lies in $A$, since it cannot be $y$ and has degree two in $P$. The graph $P[A]$ is a star, so at most one vertex $z$ of $A$ can be outside $P$, and if present it must be matched to $v$ by Lemma 2. There is no edge between tips in $B$. Thus each tip needs both a matching edge and an additional neighbor $z$ outside $P$ besides its spoke to $y$ to attain degree five. This also rules out $u=y$, since in that case its spoke is already counted. Consequently $u$ has degree at least five in $P$, giving at least four tips. They all see $z$ and are matched to one another, since $v$ is matched to $z$. But then the set $Z$ of Lemma 2 at $z$ contains at least two matching edges, impossible.

## 5. The other shapes

By minimality and the list in Lemma 5 of [the near-tight core reduction](bipartite-core.md), the only possibilities left for $P$ are a five-wheel, a five-clique missing an edge or a clique with attachments. Each has diameter two, so $B$ induces just $P$ on its vertices. Otherwise an additional edge would itself belong to a triangle.

In the five-clique missing an edge all degrees are at most four. All vertices except possibly $y$ would belong to $A$, giving a triangle in $J-M$ even if one vertex is excluded.

For the wheel the five rim vertices have degree three, so each is in $A$ unless it equals $y$. If $y$ is the center, all support vertices in $A$ are unmatched and no vertex outside the support can be matched either by Lemma 2, contradicting $m>0$. If $y$ is on the rim, the center sees $y$ and a rim vertex of $A$, so is itself in $A$, forcing a triangle in $J-M$.

Suppose then that $y$ is outside the wheel. Now $P[A]$ consists exactly of the five rim edges by triangle-freeness. If $z\in A$ lies outside $P$, use the notation of Lemma 2. For empty $I$ its proof gives at least three neighbors of $w$ in $P[A]$, impossible. In the case $I=\lbrace ab\rbrace$ and $Z=\lbrace a,b,c\rbrace$, take $wa$ present as in that proof. The replacement by $zwc,abz,ywa$ is possible even when both $wa,wc$ are on $P$, since these would be rim edges. A packing of size two can avoid any two rim edges, as the three remaining wheel faces include two nonconsecutive ones. This excludes $z$. Thus $A$ consists of the five rim vertices. Each has its three wheel neighbors, the spoke to $y$, and at most one further neighbor by a matching edge, since $B$ induces just $P$ there. Degree at least five would require a perfect matching on five vertices.

In the last shape each attached clique has at least two private vertices off the attachment edge, of degree at most four in $P$. They all lie in $A$, since $y$ cannot be in a clique with any of them. Thus each attached clique has order four, the two private vertices are in $A$ and the attachment endpoints are not. With a single attachment the same holds for the central clique, by symmetry. With two or more attachments at most one vertex of the central four-clique lies on no attachment. Consequently $P[A]$ has maximum degree at most one.

Lemma 2 again puts all of $A$ on the support, so $J-M=P[A]$. Since $J$ has minimum degree at least two by multiplicity, $J-M$ and $M$ must both be perfect matchings. Their union is bipartite, violating [the link component reduction](cycles.md).

This proves Theorem 1. $\square$

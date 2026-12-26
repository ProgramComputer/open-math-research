# Unexposed edges form a matching in every five-clique

Proposed continuation of the exceptional graph investigation, 26 December 2026. Use the setting of [the triangle deficit theorem](triangle-deficit.md). In particular $W$ is a smallest exceptional graph with packing number $h$, and $\tau(W)=2h-1$.

**Theorem 1.** In each five-clique of $W$, the edges lying on no triangle outside that clique form a matching.

This is the analogue of [Shi's observation at the start of the near-triangle proof](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2491-L2516). The same initial deletion leaves us to analyze a possible near-tight remainder, which need not be classified.

## 1. Two nonadjacent vertices of the remainder

First note that the exposed edges of a unit cannot all lie in one minimum cover of the unit. For a four-clique this follows from [Corollary 2 of the exposure restriction](exposure.md). For a five-clique with this property choose one exposed edge $l$, available by triangle connectedness. Retain just $l$ and delete the rest of the unit. We can pack two triangles there avoiding $l$ and cover all lost triangles by the given minimum cover including $l$. As in [the five-clique argument in the triangle deficit theorem](triangle-deficit.md), classification of the remainder is impossible by adjoining a four-clique avoiding $l$. Near-tightness is impossible by the last two sections of the exposure restriction applied with just one retained edge.

Suppose a five-clique $Q$ on $a,b,c,d,e$ has two incident unexposed edges $ab,ac$. Remove the two triangles $abc,ade$, meaning all six edges, and call the remaining graph $B$. The four edges $bc,ad,ae,de$ cover all lost triangles. Thus $\nu(B)=h-2$ and $B$ is classified or near-tight. At least one of the retained cross edges $bd,be,cd,ce$ is exposed in $Q$. Otherwise the four cover edges are a minimum cover of $Q$ containing all exposures.

Write $P$ for the triangle support of $B$. For a cross edge, being exposed in $Q$ is equivalent to lying on $P$, since the four cross edges form a chordless four-cycle in $B$. Every edge from $b$ or $c$ to a vertex outside $Q$ also belongs to $P$. In fact it can lose at most its triangle through the other of $b,c$, since $ab,ac$ are unexposed. Such an edge belongs to at least two triangles in $W$ by the triangle deficit theorem. Both $b,c$ have degree at least five by [the small component theorem](small-components.md), so each has such an edge. In particular $b,c$ are nonadjacent vertices of $P$.

More generally an edge to an outside vertex $x$ can disappear from the triangle support only if $x$ sees all three of $a,d,e$. Indeed it must lose at least two triangles, using two deleted edges at its endpoint in $Q$. Only the three edges of $ade$ could do this. Edges off $Q$ with both ends outside $Q$ remain on the support. Thus every outside vertex belongs to $P$, as it cannot lose all five or more neighbors. Any outside neighbor of $b$ or $c$ keeps all its neighbors, since it cannot see $a$.

## 2. A restriction on units of the smaller graph

**Lemma 2.** No unit isolated in $B$ exists. Moreover no unit with at most one exposed edge in $B$ contains $b$ or $c$.

**Proof.** A unit $U$ of $B$ contains at most two vertices of $Q$. For an isolated unit with at most one such vertex, at most two exposures can arise on restoration. Every new exposure uses a deleted edge through that vertex, excluding the unexposed $ab,ac$ when the other endpoint of the exposure lies outside $Q$. Each outside vertex of an isolated unit has at most one neighbor in it. This gives too few exposures by the exposure restriction.

Suppose $b$ belongs to a unit $U$ with at most one exposure in $B$. If there is no other vertex of $Q$ in $U$, then only $bc$ can give new exposures. The vertex $c$ has at most two neighbors in $U$, and if two then their joining edge is the only old exposure. Hence the total exposure set has size at most two or is confined to a triangle. The first alternative is impossible by the exposure restriction. In the second, a vertex of $U$ outside that triangle would have a complete link component of order at most four.

Otherwise take $b,d$ in $U$, after interchanging $d,e$ if necessary. Apart from $bd$, any further new exposure has the form $bp$ through $c$ or $dp$ through $a$ or $e$, with $p$ outside $Q$. The case through $a$ is impossible since $ap$ and $bp$ would expose $ab$. For $bp$ through $c$, the triangle $cdp$ already in $B$ makes $dp$ an old exposure of $U$. For $dp$ through $e$, the triangle $bep$ makes $bp$ an old exposure. Since there is at most one old exposure, in all cases the resulting exposures are confined to a triangle or fewer edges, again impossible.

This also deals with $c$ by symmetry. Every pair from $Q$ in a unit of $B$ is a cross edge, meeting $b$ or $c$. We have thus exhausted the possibilities for an isolated unit too. $\square$

## 3. Locating the two vertices

The graph $B$ must therefore be near-tight, with $P$ its unique triangle component.

Suppose first that there is an unavoidable edge $g$. By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $B-g$ is classified. Each unit there has at most one exposure in $B$, since an endpoint of $g$ outside the unit has at most one neighbor in it in $B-g$. Thus by Lemma 2 neither $b$ nor $c$ belongs to any such unit. Each must therefore be an endpoint of $g$ or a tip of one of its pages. Since they are nonadjacent, both must be tips, and their neighbors on $P$ are exactly the endpoints of $g$.

Some cross edge lies on $P$, so one endpoint of $g$ is $d$ or $e$, say $d$. The other is a vertex $x$ outside $Q$ since $de$ is absent and neither $b$ nor $c$ sees $a$ in $B$. In $W$ the vertex $b$ has precisely the four neighbors in $Q$ and $x$. Among the four, $x$ sees $c,d$ by the two pages. It misses $a$ by nonexposure of $ab$ and it misses $e$, since otherwise $be$ would also lie on $P$. Thus the link at $b$ is the four-clique on $a,c,d,e$ with $x$ attached to $c,d$. Remove the matching $cd,ae$ from this link. The remaining edges form a bipartite graph covered by $c,d$. This violates [the strict endpoint theorem for a triangle-free remainder](residual-endpoint.md).

It remains that there is no unavoidable edge. By minimality the shapes from Lemma 5 of [the core reduction](bipartite-core.md), together with the five-wheel, suffice.

* In a central clique with attachments, every attached unit has just one exposure in $B$. By Lemma 2 the two nonadjacent vertices $b,c$ would both lie in the central clique, impossible.
* In a five-clique missing an edge, $b,c$ are the two nonadjacent tips. The other three vertices are adjacent to both. By the exposed cross edge one of them is $d$ or $e$, say $d$. The other two are outside $Q$ since $de,ab$ are absent. There are no further outside vertices by Section 1. Neither of these two can see $a$ in $W$ by nonexposure of $ab$, so the degree of $a$ is only four.
* In a five-wheel, $b,c$ are rim vertices at distance two. Each of the other three rim vertices sees at least one of them. Thus none of the three is $a$ and at least one is outside $Q$. By Section 1 this outside vertex keeps all its neighbors, but its degree in the wheel is only three.

These contradictions prove Theorem 1. $\square$

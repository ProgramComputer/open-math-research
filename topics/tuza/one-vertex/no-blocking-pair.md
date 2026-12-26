# Avoiding every pair in a smallest exceptional graph

Proposed continuation of [the three-deletion argument](removal.md), 26 December 2026.

## 1. Statement

Continue to assume the joint assertion on all subgraphs. Let $W$ be a smallest exceptional graph by edge count. Thus $\tau(W)=2\nu(W)-1$, its clique rank is at most $\nu(W)-2$, and it is a single triangle component other than a five-wheel. Ignore isolated vertices.

**Theorem 1.** For any two distinct edges of $W$ there is a maximum triangle packing using neither edge.

The [question following Shi's near-triangle theorem](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2742-L2754) concerns a near-tight remainder after removing a triangle in a first failure. The result here concerns a smallest exceptional subgraph. The minimality assumption matters. We do not assume it of a general remainder from Shi's question.

Write $h=\nu(W)$. Assume $D$ is a blocking pair and set $F=W-D$. Then

$$
2h-3\le\tau(F)\le2\nu(F)\le2h-2.
$$

By [the three-deletion theorem](removal.md), $F$ is not classified. Thus it is near-tight of packing number $h-1$. It has no unavoidable edge by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). By minimality and Lemma 5 of [the core reduction](bipartite-core.md), its only unclassified component $P$ is a five-wheel, a five-clique minus one edge or a clique with attachments as listed there.

The main observation is that each such component has diameter two. Consequently after excluding isolated clique components, every old edge outside $P$ must touch a vertex outside that support. Small links then leave almost no place for the missing vertices.

## 2. Removing isolated clique components

We use [the exposure restriction](exposure.md) and [the small component theorem](small-components.md). Each unit has at least three exposed edges in $W$, and every link component has at least five vertices.

Suppose $F$ has an isolated unit $U$. A triangle using just one edge of $D$ can expose at most one edge of $U$ per deletion, since an outside vertex sees at most one vertex of $U$ in $F$. Thus $D$ must contain two edges $xa,xb$ with $a,b\in U$ and $x$ outside, so the triangle $xab$ supplies the third exposure. All exposures are then confined to the triangle on $a,b$ and the at most one old neighbor of $x$ in $U$. Some other vertex of $U$ is incident with no exposure and its link has a complete component of order at most four. This is impossible.

Hence the entire triangle support of $F$ is $P$. Every two nonadjacent vertices of $P$ have a common neighbor in $P$. This holds for the attached cliques since they pairwise intersect, including any two attachments. Thus $F$ induces just $P$ on its vertices, since any additional edge there would itself be on a triangle.

## 3. Outside vertices

Let $x$ lie outside $P$. If it were incident with neither deletion, its link would have at most two edges. Suppose it is incident with just one deletion $xy$. All edges of the link at $x$ must touch $y$ except possibly the other deletion. Since a bipartite link component is impossible by [the link reduction](cycles.md), the other deletion is an edge $ab$ of the link with both ends adjacent to $y$. The whole link is a star at $y$ with this one extra edge. In particular it has another leaf $c$.

Pack $xab,xyc$ and put $B=W-x-\lbrace ab,yc\rbrace$. The payments $ab,yc,xy$ suffice to extend a cover of $B$, since $xy$ covers every triangle at $x$ other than $xab$. Hence $\nu(B)=h-2$ and $B$ is classified. Moreover $h\ge3$ since $W$ contains the four-clique $xyab$ and has rank at most $h-2$.

Take a clique component $U$ of $B$. It gains at most two exposures on restoring $W$. Indeed each deleted matching edge can contribute at most one through triangles not using $x$, by the outside-neighbor rule. A further exposure at $ya$ or $yb$ via $x$ is already counted via $yab$. A further exposure at $yd$ for a leaf $d$ different from $a,b,c$ would prevent $U$ from containing either $a$ or $b$, since $d$ is adjacent to neither. Then no exposure via $ab$ is possible in $U$. There can be at most one such further exposure, since any two leaves other than $a,b$ are nonadjacent. This violates the exposure restriction.

Consequently every vertex outside $P$ must be incident with both deletions. There is at most one such vertex.

## 4. The degree contradiction

If there is no outside vertex, every vertex has gained at most two neighbors from $P$ to $W$, with at most four gains in total. If there is one outside vertex, each vertex in $P$ has gained at most this one neighbor since both deletions touch it. We also know every vertex of $W$ has degree at least five.

In a five-wheel the five rim vertices have degree three. In a five-clique missing an edge the two tips have degree three and the other three vertices degree four. Both shapes violate these degree requirements.

For the remaining shapes call a vertex of an attached clique private if it is off the attachment edge. If there is just one attachment, also treat the vertices of the central clique off that edge as private in their own clique. Each private vertex has degree one below the order of its clique.

* With no outside vertex, an attached four-clique has two private vertices each requiring two further neighbors. An attached five-clique has three private vertices each requiring one. In either case the two deleted edges can contribute only two gains on the private vertices of that clique, since its internal edges are already present.
* With one outside vertex $x$, no clique with private vertices can have order four. We therefore have at least two five-cliques with disjoint triples of private vertices. Every one of these vertices must see $x$ in $W$. But in $F$ the vertex $x$ sees at most one vertex of each clique or it would belong to the triangle support. This would require two deleted edges to each triple.

These contradictions prove the theorem. $\square$

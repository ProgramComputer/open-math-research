# Excluding a complete link component of order four

Proposed continuation of [the exposure restriction](exposure.md). Use its notation and setting of a smallest exceptional graph $W$.

**Theorem 1.** No connected component of a link in $W$ is a four-clique.

## 1. Matching and cover choices

Suppose a component in the link of $y$ is a four-clique on $A=\lbrace a,b,c,d\rbrace$. Write $Q$ for the five-clique with these vertices and $y$. Only the six edges in $A$ can be exposed in $Q$. Since $Q$ has rank two, $h=\nu(W)\ge4$.

Take a perfect matching $M$ of the four-clique on $A$. If there is an unexposed edge in $A$, choose $M$ to contain such an edge. Let

$$
B=W-\lbrace yi:i\in A\rbrace-M.
$$

The four edges in $A$ retained in $B$ form a chordless four-cycle. Those among them exposed in $Q$ are exactly those on triangles of $B$. By Theorem 1 of the exposure restriction, at least two adjacent retained edges are exposed in $Q$. Otherwise all exposures would be in $M$ and a matching in that four-cycle, hence contained in a four-cycle themselves.

Pack $M$ at $y$ and extend a cover of $B$ by paying $M$ and two spokes at $y$ to a vertex cover of the four-cycle. Thus $\nu(B)=h-2$ and $B$ is near-tight or classified.

There is no isolated unit $U$ in $B$. To see this, note that all new exposures in $U$ must come through a triangle using an edge of $M$. Indeed any exposure at a retained edge in $A$ coming through $y$ is also obtained from a triangle in $A$ using a matching edge. The unit $U$ contains at most two vertices in $A$. For each matching edge it has at most one new exposure, since otherwise the two tips inside $U$ would produce a triangle in $B$ with the matching endpoint outside $U$. Thus at most two edges of $U$ are exposed in $W$, contrary to Corollary 2 of the exposure restriction.

Consequently $B$ is near-tight, since it has positive packing number. It has a single triangle component. No minimum cover of $B$ contains two adjacent retained edges of the cycle, since a single spoke would then cover the rest of the cycle and we would save one payment.

By minimality the component of $B$ is a five-wheel or has rank $\nu(B)-1$. If $B$ has no unavoidable edge, then in the second case we have the shapes listed in Lemma 5 of [the core reduction](bipartite-core.md).

## 2. When all six edges are exposed

In this case the entire four-cycle in $A$ lies on the support of the single triangle component of $B$. No five-wheel, five-clique missing an edge, or clique with the attachments in the list contains an induced four-cycle. For the last assertion one can remove attached cliques one at a time. A cycle passing from an attached clique to the rest and back must use the two common vertices, whose joining edge is a chord unless the whole cycle is in one of the two parts.

Thus $B$ has an unavoidable edge $g$ and $F=B-g$ is classified by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). Take a minimum cover of $B$ paying $g$ and the edge in $A$ in every unit of $F$ that contains one. Each unit sees at most one such edge.

Any unpaid cycle edge must lie on a page through $g$, hence meet $g$. If both endpoints of $g$ lie in $A$, no other cycle edge is on such a page, because the cycle is chordless. If neither lies in $A$, no cycle edge meets $g$. Otherwise only edges at a single cycle vertex can be unpaid. In every case at least two adjacent cycle edges are paid, a contradiction.

## 3. When one matching edge is unexposed

Write $M=\lbrace ab,cd\rbrace$ with $cd$ unexposed in $Q$. No retained cycle edge can occur in **any** minimum cover of $B$. For example, if $ac$ is paid then pay $ab,bc,yd$ as well. These four edges cover $Q$, and no external triangle at $cd$ is lost. The other choices work by relabeling within the two pairs. This excludes the five-wheel and the five-clique missing an edge, where every support edge belongs to a minimum cover.

Suppose first that $g$ is unavoidable. Let $F=B-g$ again. The cover in Section 2 shows that every exposed cycle edge lies on a page through $g$, and that $g$ has just one endpoint in $A$. Hence all the exposed cycle edges form the two-edge star at this endpoint. The endpoint cannot be $a$ or $b$. Indeed if the two pages were $acp,adp$ with $g=ap$, then $cdp$ would expose $cd$. By symmetry $g=cp$ with $p\notin A$, and $ac,bc$ are the two exposed cycle edges.

There is a unit $U$ in $F$ since $\nu(F)=h-3\ge1$. The unit gains at most one exposure on passing from $F$ to $B$. In fact it misses at least one endpoint of $g$, and two neighbors of that missing endpoint in $U$ would put it in $U$ as well. Thus it must gain at least two more on passing from $B$ to $W$, by Corollary 2 of the exposure restriction. All these additional exposures are through $ab$. Indeed the retained edges in $A$ are also exposed by triangles on $ab$ and $cd$ brings no external triangles. Thus after interchanging $a,b$ if necessary, $U$ contains $a$ and two different neighbors $s,t$ of $b$. Now $bst$ lies in $B$ outside $U$ and must use $g$, since $st$ lies in $U$. This requires $b$ to be an endpoint of $g=cp$, impossible.

Finally consider a central clique with attachments. With at least two attachments, every edge in each attached unit can be paid in a minimum cover by using a different attachment for the shared payment. Thus the two adjacent exposed cycle edges would both have to be in the central clique. Their two noncommon endpoints are nonadjacent in $B$, making this impossible.

We have two cliques meeting in a single edge. To be unpayable, a cycle edge has to be in a four-clique and incident with the shared edge without equaling it. Thus the two adjacent exposed cycle edges are in different four-cliques and their common endpoint lies on the shared edge. Its other endpoint is outside $A$, since the shared edge is payable. As in the unavoidable case, the common endpoint cannot be $a$ or $b$ or this other endpoint would expose $cd$. Hence label the exposed cycle edges $ac,bc$ and the intersection $cp$, with $p\notin A$.

In the clique containing $a$ pack the face avoiding $ac,ap$. In the other pack the face avoiding $bp,cp$. These two triangles are edge-disjoint since the second misses $cp$. They are a maximum packing of $B$. The vertex $d$ is outside both cliques since it misses $c$ in $B$. Thus we can append all three triangles $yac,ybd,abp$, exceeding $h$.

This proves Theorem 1. $\square$

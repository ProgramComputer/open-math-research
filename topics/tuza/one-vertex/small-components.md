# The other connected links on four vertices

Proposed continuation of [the near-tight core reduction](bipartite-core.md), using the smallest exceptional graph $W$ of [the exposure restriction](exposure.md). Put $h=\nu(W)$.

**Theorem 1.** Every link component in $W$ has at least five vertices.

By [the link component reduction](cycles.md), [the triangle case](triangle-component.md) and [the four-clique case](four-component.md), only a triangle with one pendant edge and a four-clique missing one edge remain. In both cases choose a maximum matching of size two. Write $y$ for the center vertex, $J$ for the link component, and $A$ for its vertex set. Remove the four spokes from $y$ into $A$ and the two matching edges to obtain $B$. Pack the matching at $y$.

## 1. A triangle with one pendant edge

Write the triangle as $abc$ with pendant edge $ad$. Use the matching $bc,ad$, leaving the two edges at $a$. Pay $bc,ad,ya$ for all lost triangles. Thus

$$
2h-4\le\tau(B)\le2\nu(B)\le2h-4.
$$

The graph $B$ is classified. Any clique component can gain at most two exposures on restoring $W$. Indeed exposures at $ab,ac$ through $y$ are also obtained from the triangle $abc$ using $bc$. For either matching edge the missing endpoint outside the clique cannot see two vertices in it. Otherwise the two tips and that endpoint would form an external triangle already in $B$. This contradicts [Corollary 2 of the exposure restriction](exposure.md). Thus $B$ has no triangles and $h=2$, contrary to $r(W)\le h-2$ since $yabc$ is a four-clique.

## 2. A four-clique missing one edge

Let the absent edge be $cd$. Take the matching $ac,bd$, leaving the path $c,b,a,d$. Paying $ac,bd,ya,yb$ gives $\nu(B)=h-2$, and $B$ is near-tight or classified. Again an isolated unit could gain at most two exposures, since all retained edges in $A$ belong to triangles using a deleted matching edge. As before $h\ge3$, so $B$ is near-tight with only one triangle component. By minimality it has either a five-wheel component or rank $\nu(B)-1$.

Call a link edge external if it lies on a triangle whose third vertex is outside the five vertices $y,a,b,c,d$. Among the three retained link edges these are precisely the edges on the triangle support of $B$. Neither $bc$ nor $ad$ can be paid in **any** minimum cover of $B$. Indeed payment of a path end edge leaves a two-edge path covered by one spoke, saving one payment. The same conclusion applies to $ac,bd$ in the new remainder $B'$ after switching the matching. Whether an edge is available depends on the specified remainder.

We need two facts about edges on the support that are absent from all minimum covers. Call them unavailable.

**Lemma 2.** At most one of $bc,ad$ is unavailable in $B$. If two incident edges of the path are unavailable, there is a vertex outside $A\cup\lbrace y\rbrace$ adjacent in $B$ to all three of their endpoints.

**Proof.** Every support edge belongs to some minimum cover in the five-wheel and in a five-clique missing an edge. For the other cases we use the shape list at the start of Lemma 5 of [the near-tight core reduction](bipartite-core.md) or the unavoidable-edge case.

Suppose $g$ is unavoidable in packings of $B$. Then $B-g$ is classified by [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414). Paying $g$ and choosing minimum covers there shows every unavailable edge lies on a triangle through $g$ but differs from $g$. Thus $g$ has exactly one endpoint on the path if there is an unavailable path edge. Both endpoints cannot lie on the path, since it is induced and triangle-free. All unavailable path edges therefore meet at this one endpoint and the other endpoint of $g$ is the required vertex. It cannot be $y$ since the spokes are absent.

For a central clique with two or more attachments, every attached unit edge can be paid by choosing another attachment for the shared payment. So unavailable edges all lie in the central clique and cannot include two edges of the path.

For two cliques sharing an edge $l$, every unavailable edge belongs to a four-clique and is different from but incident with $l$. Two unavailable path edges would have to be in different cliques, since the induced path is triangle-free. If $bc,ad$ were both unavailable, $l$ would have to join their endpoints, so $l=ab$. But the clique on $bc$ would then contain $a,c$, impossible. If two adjacent path edges are unavailable, their common endpoint lies on $l$. Its other endpoint lies outside the path, since each of the cliques contains the corresponding two path vertices and the path is triangle-free. This gives the second conclusion. $\square$

## 3. The only possible external edges

By Lemma 2 at most one of $bc,ad$ is external, and at most one of $ac,bd$ is external. At least one of $ac,bc$ is external. Otherwise the link of $c$ would have a triangle component on $y,a,b$, since $cy$ has no other triangle either. This contradicts [the triangle case](triangle-component.md). The same applies to $ad,bd$ at $d$. Hence after possibly interchanging $a,b$ we have exactly the two external edges $ac,ad$ among the four.

Return to $B$ for the matching $ac,bd$. If $ab$ could be paid by a minimum cover, it would already cover both $abc$ and $abd$. Pay $ac,ya,yb$ as well. Since $bd$ has no external triangle, this covers everything with one payment saved. Thus if $ab$ is external it is unavailable in $B$, as is $ad$. By Lemma 2 some vertex outside the five vertices sees $a,b,d$, which would make $bd$ external. Consequently $ab$ is not external.

Delete all edges of the five-vertex graph on $y,a,b,c,d$, obtaining $F$. Pack $yac,ybd$. Pay $ac,ad,yb$, a three-edge cover of this five-vertex graph containing both external edges. Hence $\nu(F)=h-2$ and $F$ is classified. Its units together with the deleted four-clique $yabc$ now have rank $h-1$, a contradiction. $\square$

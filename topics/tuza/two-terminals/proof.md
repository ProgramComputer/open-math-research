# Tuza’s inequality after deleting two vertices to a diamond-free graph

**Reviewed partial theorem, 24 December 2026.** [Result and scope](README.md) · [Independent agent-assisted blind review](report.md) · [Extension to books](books.md) · [Ordered pieces](glue.md)

Formal verification is ⬜ None. The written argument does not require the finite checks.

Let $G$ be a finite simple graph. Write $\nu(G)$ for the maximum number of pairwise edge-disjoint triangles and $\tau(G)$ for the minimum number of edges that meet every triangle. [Tuza’s conjecture](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le 2\nu(G)$ for every $G$.

**Theorem.** Suppose there are two distinct vertices $u,v$ such that $J=G-\lbrace u,v\rbrace$ has no induced diamond, where a diamond is a four-clique with one edge missing. Then $\tau(G)\le 2\nu(G)$. The terminals $u,v$ may be adjacent or nonadjacent. Their degrees, their neighborhoods in $J$, and the number and sizes of the maximal cliques of $J$ are unrestricted.

Call $G$ *tight* when $\tau(G)=2\nu(G)$. We call $u,v$ the *terminals*, $J$ the *exterior* and an edge joining a terminal to a vertex of $J$ a *spoke*. To *buy* an edge means to include it in the cover. A bought edge can also occur in the packing. Only the triangles within the packing must be edge-disjoint.

**Coupling in the tight case.** If $uv$ is absent and $\tau(G)=2\nu(G)$, there is a maximum packing and a minimum cover of $G$ such that every packed edge incident with either terminal lies in the cover. This is an existence statement for the specified pair of terminals. We choose the packing and the cover together.

Process the exterior one clique at a time. Buying each packed spoke protects the packing from conflicts with later cliques. It also covers any terminal triangle that a later clique loses by ignoring that spoke. Fully available cliques of three small orders pose a problem in isolation. Two that meet can split the two spokes at a common vertex between them. Any that remain disjoint can be handled last, giving a strict saving even if some packed spokes are left outside the cover.

## A local construction

In a diamond-free graph every edge belongs to a unique maximal clique. Indeed, any two common neighbors of its endpoints must be adjacent. Partition $E(J)$ into the edge supports of the maximal cliques of $J$ of order at least two. We call these supports *blocks* and identify a clique block with its vertex set $C$ when specifying lists of neighbors. Distinct blocks share at most one vertex. Each triangle in $J$ lies inside one block.

Temporarily ignore $uv$. Every remaining triangle either lies in $J$ or contains exactly one terminal and a single edge of $J$. Thus each is assigned to a unique block. For a block $C$, let $A,B\subseteq C$ specify the currently available spokes, namely $ua$ for $a\in A$ and $vb$ for $b\in B$. Consider the graph on $C$ and the terminals with just the edges of $C$ and these spokes. We seek a packing and a cover in this graph such that

* the cover costs at most twice the number of packed triangles, and
* every packed spoke belongs to the cover.

We prove this for every $C,A,B$ except the configurations $A=B=C$ with $2\le |C|\le4$. Call these configurations exceptional. The [local search](local.py) detects precisely these exceptions through order six. We handle them jointly or last.

In the constructions below a matching $M$ in $A$ means that for every edge $ab\in M$ we pack $uab$ and buy both of its spokes. Use a matching $N$ in $B$ in the same way. Require $M,N$ to be edge-disjoint. They may share vertices. Their packed triangles pay exactly for their spokes. We must still pack triangles in $C$ avoiding $M\cup N$ and use their budget to cover all triangles in $C$ and the terminal triangles with no spoke bought. In particular, buying all edges internal to the two parts of any bipartition of $C$ covers its triangles. This also pays for all remaining terminal triangles if the unbought neighbors of each terminal lie within one part.

### Small blocks

Assume $|A|\ge |B|$ by symmetry.

* **Order two.** Only $A$ can contain both vertices. If so, use their edge as $M$. Otherwise there is nothing to cover.
* **Order three.** Pack the triangle of $C$. If neither list is full, buy the edge of each list of size two, adding any one edge if neither has size two. If $A=C$, choose a vertex $x$ outside $B$. Buy $ux$ and the edge opposite $x$.
* **Order four.** We shall use at most one edge for each matching. When both are present they are distinct and intersect. Thus one can pack an additional triangle of $C$ by omitting their common vertex, or an endpoint of the single chosen edge. With no matching edges any triangle works. This pays for a pair of opposite edges in $C$.
  * If $2\le |A|\le3$, take any edge of $A$ as $M$. For $|B|=3$ take an edge of $B$ distinct from it but meeting it. Indeed, the three-set meets the pair at some vertex. At least one of the two edges in the three-set through that vertex differs from the pair. Otherwise leave $N$ empty. Each unbought list has at most one vertex except possibly $B$ of size two. Include that pair when choosing the opposite edges. If $|A|\le1$, use neither matching and buy any opposite pair.
  * If $A=C$, then $|B|\le3$. For $|B|\le2$ take an edge of $C$ containing every vertex of $B$ as $M$ and leave $N$ empty. For $|B|=3$ take any $M$ of size one, and choose a distinct intersecting edge in $B$ as $N$. Buy the edge of $M$ and its opposite.
* **Order five.** Any two specified edges can be avoided by a packing of two triangles in $C$. Choose a vertex outside the endpoints of both specified edges as the common tip of the packed triangles. On the other four vertices one of the three perfect matchings avoids both edges. Join that matching to the tip. The two triangles pay for the four internal edges of a $2+3$ split.
  * If $A,B$ contain the same four-set, use distinct perfect matchings on that four-set for $M,N$. The third perfect matching there and the remaining vertex give the two interior triangles. Both unbought lists have size at most one.
  * If both lists have size four but are distinct, label them $1234,1235$. Use $12$ and $13$ as matching edges. The remaining pairs $34,25$ fit in different parts.
  * Otherwise $|B|\le3$. If $|B|=3$, use one edge on each list, chosen distinct. The unbought lists have sizes at most three and one. If $|B|\le2$ and $|A|\ge2$, take as $M$ one edge of $A$ containing $A\cap B$ and leave $N$ empty. The unbought lists are disjoint with sizes at most three and two. If both lists have size at most one use no matching edges. In each case a $2+3$ split as required exists.
* **Order six.** Split $C=X\sqcup Y$ with $|X|=4$ and $|Y|=2$. Reserve one perfect matching on $X$. Use the other two perfect matchings with the two different vertices of $Y$ as tips, packing four triangles. Buy all seven edges internal to $X,Y$.
  * If $|A|\le1$ choose $Y$ outside $A\cup B$. If $A\setminus B$ is nonempty and $|A|\ge2$, take $Y\subseteq A$ containing a vertex outside $B$. Use the edge of $Y$ for $M$, and buy the at most one $B$-spoke to $Y$ with the spare unit.
  * If $A=B$ and $|A|\le4$, choose $Y$ outside $A$. If $A=B$ has size five or six, choose $X\subseteq A$ of size four. Use the reserved perfect matching on $X$ for $M$. If $Y\subseteq B$, use its edge for $N$. Otherwise $B$ meets $Y$ in one vertex, whose spoke at $v$ we buy with the spare unit. Thus at $u$ the unbought list lies in $Y$, and at $v$ it lies in $X$.

### Larger blocks

Write $n=|C|\ge7$ and $m=\lfloor n/2\rfloor$. Split $C=X\sqcup Y$ with $|X|=\lceil n/2\rceil$ for even $m$, and $|X|=m+1$ for odd $m$. We first pack triangles with two vertices of $X$ and one tip in $Y$. Use a different matching on $X$ for each tip, choosing pairwise edge-disjoint matchings of size $\lfloor |X|/2\rfloor$.

A set of odd order $r$ admits $r$ such matchings. Label its vertices modulo $r$ and group pairs by their sum. Each group misses just one vertex and is a matching. For even order $r$, do this on $r-1$ vertices and use the last vertex to complete each matching. Hence there are $r-1$ perfect matchings. In both cases use as many of the matchings as possible subject to having distinct tips. An edge within $X$ occurs in at most one matching. An edge between $X$ and $Y$ is used at most once because each tip has a single matching.

Buy all internal edges of the two parts. With $x=|X|$ and $y=|Y|$, the numbers of interior triangles $p$ and bought edges $c$ satisfy

$$
p=\lfloor x/2\rfloor\min(y,x-1+(x\bmod 2)),\qquad
c=\binom{x}{2}+\binom{y}{2}.
$$

Substitution gives the following budgets.

| Parity | $\lvert X\rvert$ | $\lvert Y\rvert$ | $p$ | $c$ | $2p-c$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $m$ even, $n=2m$ | $m$ | $m$ | $m(m-1)/2$ | $m(m-1)$ | $0$ |
| $m$ even, $n=2m+1$ | $m+1$ | $m$ | $m^2/2$ | $m^2$ | $0$ |
| $m$ odd, $n=2m$ | $m+1$ | $m-1$ | $(m^2-1)/2$ | $m^2-m+1$ | $m-2$ |
| $m$ odd, $n=2m+1$ | $m+1$ | $m$ | $m(m+1)/2$ | $m^2$ | $m$ |

No edge inside $Y$ is yet packed. We shall use matchings in $A\cap Y$ and $B\cap Y$ to pay their spokes, leaving all unbought spokes in $X$. For two prescribed even sets this can be done by edge-disjoint perfect matchings unless they are the same pair. Indeed choose the matching on the smaller set first. If the larger set has size at least four, take the edges of the first matching whose two ends lie in that set. Complete them to a perfect matching on the larger set. Ordering its edges cyclically, match the second end of each edge to the first end of the next.

For odd $m$ at least two units remain in the budget. In fact $m=3$ forces $n=7$, with three units to spare. Otherwise $m\ge5$ and the table gives at least $m-2$ units. On each list of odd size inside $Y$ buy one spoke separately. If the even remainders are the same pair, handle the following distinction. If either original set had odd size, it had size three. Changing its removed vertex makes the remaining pairs different. If both original sets were already the same pair, match one and buy both spokes of the other with the two spare units. This proves the claim in this case.

For even $m\ge4$, we can choose $Y$ so that both intersections are even and are not the same pair. Divide the vertices into four classes by membership in $A,B$. Pair up vertices within each class, leaving at most four unpaired vertices. This gives at least $(n-4)/2\ge m/2$ pairs. If a class belonging to exactly one list supplies a pair, take it and any other $m/2-1$ pairs to form $Y$. The intersections differ. Otherwise the classes belonging to exactly one list have size at most one each. If either remaining class has size at least $m$, take $Y$ entirely in it. The intersections are then both empty or both of size at least four. Otherwise the total size is at most $2(m-1)+2=2m$. Since $n\ge2m$, we have $n=2m$, the two large classes of size $m-1$ each, and the other two of size one each. Take one vertex of each class and a further $m-4$ vertices of the class in neither list. The intersections are distinct pairs. This completes the local construction.

## Processing the blocks

Initially all actual spokes are available. Repeatedly process any nonexceptional block using its available spokes and the construction above. Remove the block from the list and declare every bought spoke unavailable. Each packed spoke is thereby removed from future use. All triangles of the processed block and its terminal triangles are covered, since a spoke unavailable at the start was already bought. Interior edges are exclusive to their block. Thus the packing and covering budgets add without any packing conflict. Isolated vertices of $J$ can contribute only to the triangles through $uv$ handled at the end.

Whenever only exceptional blocks remain and two of them meet at $x$, give the first block the $ux$ spoke but omit $vx$ from its available list. Give the second block $vx$ and omit $ux$. Each can now be processed by the order two, three or four construction, with its assigned spoke bought. At order two use the edge for the full list. At order three choose $x$ as the vertex whose spoke is bought. At order four take the full list’s matching edge through $x$. Each omitted spoke is paid by the other block, so the joint choices cover all the required triangles. After the joint step update the available spokes. Process any blocks that have become nonexceptional. Repeat until the remaining blocks are exceptional and vertex-disjoint. Each step removes at least one block.

If some exceptional blocks remain, handle each separately with one unit to spare. Their spokes are all available and cannot be used by another remaining block, so we may drop the requirement to buy each packed spoke.

* On $ab$, pack $uab$ and buy $ab$.
* On $abc$, pack $uab,vac$ and buy $ab,ac,bc$.
* On $abcd$, pack $uab,vac,bcd$ and buy $ua,va,bc,bd,cd$. The unbought edges lie across the split $\lbrace u,v,a\rbrace,\lbrace b,c,d\rbrace$.

If $uv$ is present, pay for it using a spare unit. This handles every remaining triangle.

If no exceptional block remains, every packed spoke has been bought. When $uv$ is present and a triangle $uvx$ is uncovered, both spokes of that triangle are unused. Append it to the packing and buy $uv$. Otherwise there is nothing left to do.

These steps give a packing $P$ and a cover $W$ satisfying

$$
\tau(G)\le |W|\le 2|P|\le 2\nu(G).
$$

This proves the inequality. If $uv$ is absent and $G$ is tight, equality holds throughout. Each unpaired exception would have saved one unit with no need to buy $uv$, making the middle inequality strict. Hence no such exception remained. The packing is maximum, the cover is minimum and every packed spoke is in that cover.

## Relation to the general problem

This construction addresses the [packing and cover question](../connections/polyhedral/README.md#a-different-sufficient-condition) suggested by [Magicalliuning’s two-terminal criterion](https://gist.github.com/Magicalliuning/20644148999f9545754919aaa02d6fb0/c46d8f22444f0c1753c1bed862d2347628d5a0a3#file-readme-md). It uses the exterior clique partition from the [matching-deletion argument](../connections/coding/README.md), while restoring two vertices with arbitrary neighborhoods. [Puleo’s theorem](https://arxiv.org/pdf/1510.07017v4#page=3) treats the full join of an independent set and a triangle-free graph. See the [source comparison](context.md) for these distinctions.

In any counterexample, the exterior after deleting any two distinct vertices must contain an induced diamond. The [book extension](books.md) treats some exteriors containing diamonds. The [ordered construction](glue.md) also handles specified overlaps of larger cliques. The unrestricted conjecture remains open.

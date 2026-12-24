# Active maximum triangle packings

24 December 2026. Original proof, before the [stronger marking argument](../mark-review.md). See the [independent review](../active-review.md). No priority or formal claim.

Let $P$ be a maximum packing of edge-disjoint triangles in a finite simple graph $G$. Call the edges used by $P$ blue and all others red. Each member of $P$ is called an owner. A page at an owner is a different triangle with exactly one blue edge, belonging to that owner. An owner with a page is active.

**Theorem.** If $G$ contains no four-clique and $P$ has $a$ active owners among its $k$ members, then

$$
\tau(G)\le 3k-a.
$$

In particular if every owner is active, Tuza's factor two holds. This criterion requires simultaneous activity in some one maximum packing, not simultaneous disjointness of their pages.

The following is a proof for the fully active case. To deduce the general case, pay all three edges of each inactive owner and delete them. The surviving owners are maximum since a larger packing would extend by all the deleted owners. Their pages persist. We henceforth assume all owners active.

## Base and legs

A page has a blue base and a tip (its vertex outside that base). Two pages of the same owner on different bases would enlarge the packing unless they have a common tip. In that case the common tip and the owner form a four-clique. Thus each owner has one base. Fix any one page per owner. Write the owner as $vzt$ with base $zt$, apex $v$ and chosen page $xzt$. Both $xz,xt$ are red. The vertex $x$ is not adjacent to $v$, by the absence of four-cliques. Direct the two remaining edges, called legs, from the apex $v$ toward $z,t$ respectively.

Pay all the bases. A remaining triangle has at least two blue legs. Indeed the red edges contain no triangle, and with exactly one blue edge we would have paid its base. Its legs have distinct owners, since two edges of one owner determine that owner.

Two owners with a common vertex $s$ have no other vertex in common. The chosen tip of either cannot belong to the other owner. If $s$ is the apex, the tip is nonadjacent to $s$. If $s$ is a base endpoint, its edge to the tip is red. Therefore the two pages meet along an edge if and only if both owners have a leg directed into $s$ and their tips coincide.

For any remaining triangle free of the purchased bases, try replacing its two or three owners by their chosen pages and the triangle itself. The pages do not use edges of that triangle. Its blue edges are legs, and if there is a red edge, a page would have to use the nonshared vertex of the other owner as its tip to use it. Hence some two pages conflict. They do so at the common head of two legs. This pair is unique, because a triangle with its blue legs directed has at most one vertex receiving two legs.

## The conflict graph

Its vertices are the $2k$ legs. Each remaining triangle gives a graph edge between its two legs with common head. There is at most one such triangle per pair. A vertex cover in this graph pays for all the remaining triangles. For an edge joining $v\to z$ and $w\to z$, call $vw$ its connector. The connector is red or a leg. In the latter case it is outgoing at exactly one of $v,w$.

**Exchange lemma.** If the other leg $v\to t$ of the owner has a conflict, $v\to z$ has at most one conflict with a red connector. If $vw$ is outgoing at $v$ and $v\to t$ has a conflict, then both legs of the owner have degree one in the conflict graph.

**Proof.** Suppose $v\to t$ has a conflict with $u\to t$. We have $w\ne u$, since otherwise $v,z,t,w$ would be a clique. Neither $w=t$ nor $u=z$ is possible because the owner already uses $zt$. The owners of the two partner legs $w\to z,u\to t$ are distinct. Write them $wzb,utd$. Their pages are $xzb,xtd$ with the same $x$ as for $vzt$. Here $b\ne d$, since if equal $z,t,b,x$ would be a four-clique. Also $b\ne t$ and $d\ne z$. Thus the two partner pages are edge-disjoint.

Whenever a connector $vw$ or $vu$ is blue, its owner differs from all three already named. Indeed neither $v,w,u$ is adjacent to $x$, while $z,t,b,d$ are adjacent to $x$. Every named owner has exactly one of $v,w,u$. No page of a connector owner uses $x$. An edge from $x$ to an apex among $v,w,u$ would be needed if $x$ were its tip, because the base includes one endpoint of the connector. If $x$ itself were a base endpoint it would have to be adjacent to a connector endpoint as well.

Suppose at least one of $vw,vu$ is red or they have different owners. Remove the three named owners and each blue connector owner. Use instead the two triangles $vzw,vtu$, both partner pages, and the chosen page of every removed connector owner. The new triangles $vzw,vtu$ meet only at $v$. No added page uses their blue legs. The partner pages avoid the connectors, because their red edges use $x$ and the connectors do not. A page of a connector owner cannot meet a partner page, because it avoids $x$ and their blue bases are distinct. The only possible obstructions are between two connector pages, or between such a page and a red connector. Without any obstruction the displayed replacement gains one triangle.

If both connectors are red, there is no obstruction. If $vw$ is an outgoing leg at $v$, its page omits $v$. Consequently that page misses $vu$ if red, and is disjoint from the other connector page if blue, by the rule for owners sharing $v$. Thus this case is impossible as well.

Suppose $vw$ is red. The only remaining possibility is that $vu$ points toward $v$ and the chosen page for its owner uses $vw$. Then $w$ is necessarily its tip: $v$ is a base endpoint, and $vw$ is red. For any fixed conflict involving $v\to t$, this determines $w$ uniquely. The leg $w\to z$ is a single graph edge, so there is at most one such red-connector conflict at $v\to z$.

If both connectors have one owner it must have apex $v$, since $vw,vu$ are legs. In the outgoing case every possible conflict at the second leg must therefore use the same $u$, the other end of that owner's second leg. Thus there is at most one conflict at the second leg. Applying the same argument in reverse gives the bound on the first leg.

## Conclusion

Pay the nonisolated leg of every owner with an isolated leg (nothing for two isolated legs). Remove both legs of these owners from the conflict graph. On the remaining legs each edge with a blue connector has an endpoint of degree at most one, by applying the lemma at the tail of the connector. The edges with red connectors form a matching, by the first part of the lemma. In particular the remaining graph is a forest: a cycle could use no blue-connector edge and a matching contains no cycle. The smaller class of a bipartition meets all its edges and has at most half its order. We have spent at most one additional edge per owner on average. Together with the bases, at most $2k$ edges suffice.

The stronger claim that any conflict with a red connector isolates its owner's other leg was unnecessary. In the mixed case the chosen page of the blue connector can itself use the red connector. The two-connector exchange only forces uniqueness.

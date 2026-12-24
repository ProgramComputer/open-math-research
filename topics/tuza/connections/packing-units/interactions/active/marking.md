# A supported cover from alternative pages

Let $G$ be a finite simple graph with no four-clique. Fix any maximum packing $P$ of $k$ edge-disjoint triangles. Its members are called owners. A page is a triangle using exactly one edge of the packing, on its owner. Let $a$ count owners with a page and let $r$ count those with at least two pages.

**Theorem.** There is a set of at most $3k-a-r$ packed edges meeting all triangles. In particular Tuza's bound holds whenever $a+r\ge k$. The choice of $P$ matters.

Pay and delete the three edges of each owner without a page. Every page of the remaining owners survives, and there are no new pages because no deleted edge remains in the graph. The remaining packing is maximum since any larger one extends by the deleted triangles. Call packed edges blue and all others red. It remains to spend at most $2a-r$.

## Base and legs

A page has a blue base and a tip (its vertex outside that base). Two pages of the same owner on different bases would enlarge the packing unless they have a common tip. In that case the common tip and the owner form a four-clique. Thus each owner has one base. Fix any one page per owner. Write the owner as $vzt$ with base $zt$, apex $v$ and chosen page $xzt$. Both $xz,xt$ are red. The vertex $x$ is not adjacent to $v$, by the absence of four-cliques. Direct the two remaining edges, called legs, from the apex $v$ toward $z,t$ respectively.

Pay all the bases. A remaining triangle has at least two blue legs. Indeed the red edges contain no triangle, and with exactly one blue edge we would have paid its base. Its legs have distinct owners, since two edges of one owner determine that owner.

Two owners with a common vertex $s$ have no other vertex in common. The chosen tip of either cannot belong to the other owner. If $s$ is the apex, the tip is nonadjacent to $s$. If $s$ is a base endpoint, its edge to the tip is red. Therefore the two pages meet along an edge if and only if both owners have a leg directed into $s$ and their tips coincide.

For any remaining triangle free of the purchased bases, try replacing its two or three owners by their chosen pages and the triangle itself. The pages do not use edges of that triangle. Its blue edges are legs, and if there is a red edge, a page would have to use the nonshared vertex of the other owner as its tip to use it. Hence some two pages conflict. They do so at the common head of two legs. This pair is unique, because a triangle with its blue legs directed has at most one vertex receiving two legs.

Vary the choice of page on either of those two owners while leaving the others fixed. The same pair must conflict, so the two tips must still coincide. Each owner in this pair therefore has exactly one page.

## Marking the remaining triangles

Suppose the legs entering the common head are $v\to z,w\to z$. Call $vw$ the connector. If it is red, mark both entering legs. If it is blue, mark just the entering leg whose tail is the tail of that connector. These marks hit every remaining triangle.

Suppose both legs of $vzt$ are marked, with partners $w\to z,u\to t$ owned by $wzb,utd$. The common tip of the three owners is $x$. We have $w\ne u$ since otherwise $v,z,t,w$ form a clique, and neither partner can reuse $zt$. The two partner owners are distinct. Their pages $xzb,xtd$ have disjoint edge sets. Indeed $b\ne d$ since equality would give the clique $x,z,t,b$, and the two other possible coincidences would reuse $zt$.

Each of $v,w,u$ is nonadjacent to $x$, whereas $z,t,b,d$ are adjacent to it. Hence a blue connector belongs to an additional owner whose apex is $v$ by the marking rule. Its chosen page omits $v$ and avoids all red connectors. It omits $x$ since its base contains $w$ or $u$. It cannot meet either partner page in an edge, as their red edges all meet $x$ and their blue bases are distinct. The pages of two distinct connector owners cannot share an edge, since the two owners meet at their common apex.

Let $D$ be the set of distinct owners of the blue connectors. Replace the three named owners and $D$ by $vzw,vtu,xzb,xtd$ and one chosen page per member of $D$. These triangles are edge-disjoint by the preceding checks. All their blue edges belong to removed members. The packing grows by one, even if both blue connectors belonged to a single owner. This contradiction gives at most one marked leg per owner. Since only owners with exactly one page can have marked legs, the bases and marks cost at most $a+(a-r)$, as required.

The shorter exchange arose during [review of the original proof](../active-review.md). A [separate review](../mark-review.md) checked the stronger conclusion. The argument addresses a special case of [T1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). It does not establish the bound for every graph without a four-clique.

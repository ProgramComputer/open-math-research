# A necessary core at one below equality

Structural reduction for [Tuza's triangle packing and covering conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. [Independent agent-assisted review](core-review.md) passed. No priority or formal verification claim.

## 1. The problem and the reduction

Use $\nu$ for triangle packing by edges and $\tau$ for triangle covering by edges in a finite simple graph. A triangle component is a component for adjacency of triangles by a common edge, represented by the union of their edges. A graph is classified if every triangle component is a four-clique or a five-clique. We assume the joint assertion of Ruilin Shi on every subgraph of the graph under consideration. This means $\tau\le2\nu$ with equality only for classified graphs. In particular the assumption holds inside every proper subgraph of a first failure of that assertion.

Call a graph near-tight if $\tau=2\nu-1$. It then has just one unclassified triangle component, by additivity and the joint assertion. A unit is a four-clique of rank one or a five-clique of rank two. Write $r$ for the largest total rank of a collection of edge-disjoint units. In a near-tight graph $r\le\nu-1$ by the covering cost inside the units. A five-wheel consists of a cycle on five vertices with one center joined to all five.

The [paired remainder](paired-remainders.md) has $r\le\nu-2$ by the [clique packing gap](paired-rank.md). We want to understand whether **any** near-tight graph with such a gap can occur apart from the five-wheel, allowing classified components elsewhere. Our result permits the removal of vertices with bipartite links even when the graph contains many cliques.

**Theorem 1.** Assume the joint assertion holds in every subgraph of $W$, including $W$ itself. Suppose $W$ is near-tight, has $r(W)\le\nu(W)-2$, and its unclassified triangle component is not a five-wheel. Let $y$ be a vertex on a triangle whose link $J=W[N(y)]$ is bipartite. For every maximum matching $M$ of $J$ the graph

$$
B=W-y-M
$$

has all three properties again, with $\nu(B)=\nu(W)-|M|$.

In particular a smallest exception to the proposed description has **no vertex with bipartite link** on its triangle support. A link must contain an odd cycle at every such vertex. This remains true after shrinking the support to its one unclassified component.

The proof has two parts. A matching at $y$ prices a cover by paying for its edges and a set of spokes. In the tight case we can then choose a second matching avoiding any given minimum cover of $B$. For the possible small gaps in $B$, we choose this cover to confine the second matching to a small part of the graph. A packing that uses the second matching at $y$ and just one triangle based on the first matching will usually be too large. The only surviving configuration gives a five-wheel in $W$ itself.

## 2. Paying for a matching in the link

Set $h=\nu(W)$, $A=N(y)$, and $m=|M|\ge1$. All triangles of $W-y$ use at most one edge of $J$ since $J$ is bipartite. For an edge $i=ab$ of $M$, call a triangle $abp$ off $y$ an option at $i$. Its tip $p$ is outside $A$ and its marks $ap,bp$ belong to $B$. Options at different members of $M$ are edge-disjoint.

Appending the $m$ triangles through $y$ gives $\nu(B)\le h-m$. Extend any minimum cover of $B$ by $M$ and by the spokes from $y$ to a minimum vertex cover of $J$. This costs $2m$ by König's theorem. Thus $\tau(B)\ge2(h-m)-1$, forcing $\nu(B)=h-m$. The graph $B$ is classified or near-tight.

We will repeatedly use two simple rules.

* In an isolated unit, meaning a triangle component consisting of a unit, we may put any chosen edge into a minimum cover. Over all options at **one** edge $ab$ of $M$, an isolated unit of $B$ sees at most one mark. It misses at least one endpoint of $ab$, and two neighbors of a missing endpoint in that unit would put the endpoint into the same component.
* Every clique of $B$ contains at most two vertices in $A$. An optimum packing inside a unit can avoid any specified matching of $J$ together with the marks of **one** option. Indeed the unit sees at most one matching edge and at most one mark. When both occur, they meet because the matching edge uses two vertices in $A$ and the mark uses one. In a four-clique take the face missing the common end. In a five-clique take the two triangles complementary to a four-cycle through the edges to be avoided.

**Lemma 2.** If $B$ is classified, then $m=1$ and $r(W)\ge h-1$.

**Proof.** Suppose $m\ge2$. If $J-M$ has another matching of size $m$, pack it at $y$. Any one option could be appended with $h-m$ triangles of $B$ by the second rule, which is impossible. With no options we can cover $W$ by a minimum cover of $B$ and $m$ spokes at $y$, too few. Thus $J-M$ has matching number at most $m-1$. It must be exactly $m-1$ by the original cover bound, using a vertex cover of $J-M$ instead of $J$ since $M$ is paid.

Call an option free when both marks are on no triangle of $B$. Any member $i$ of $M$ without a free option has all its options covered by suitable minimum covers in the units, by the first rule. This includes the case of no option at all. In the cover extension using $M$ and a minimum vertex cover $C$ of $J-M$, the cost is exactly $2h-1$. Thus every member of $M$ touched by $C$ has a free option. Otherwise omit that matching edge, using its paid spoke for the triangle at $y$.

Consider an edge $f$ of $J-M$.

* If it joins a member $i$ of $M$ to an unmatched vertex, then $i$ has no option. Otherwise replace the packed triangle of $i$ at $y$ by the triangle at $f$ and the option. The second rule permits the full packing in $B$.
* If it joins a member $i$ with a free option to a different member $j$, then $j$ has no option. Otherwise replace the two packed triangles of $i,j$ by the triangle at $f$, the free option and any option at $j$. The free marks need no avoidance, so the second rule again gives a packing of size $h+1$.

Some member $j$ must therefore have no option. Indeed $J-M$ has an edge. Every edge touches a matched vertex, and an edge joining two matched vertices touches a member with a free option by the condition on $C$.

Every other member must have a free option. Otherwise in the original extension using a vertex cover of the whole $J$ one could omit both $j$ and that member, using the first rule. The two packing tests now show that every edge of $J-M$ touches $j$. The nonisolated endpoints of $j$ give a minimum vertex cover of $J-M$, since their outside neighbors are disjoint by bipartiteness. This contradicts the condition on $C$. It follows that $m=1$, and the units of $B$ then give rank $h-1$. $\square$

We may henceforth take $r(W)\le h-2$, so that $B$ is near-tight for **every** maximum matching of $J$.

**Lemma 3.** For every minimum cover $C$ of $B$ and each $i\in M$ there is an option at $i$ whose marks avoid $C$. For this cover the graph $J-M-C$ has a matching $N$ of size $m$. Every edge of $N$ lies on a triangle of $B$.

**Proof.** All $2m$ payments in the original cover extension are now necessary. The first assertion follows by testing whether $i$ could be omitted. For the second, price the spokes by a vertex cover of $J-M-C$, and apply König's theorem. Finally the first assertion applies also to $N$ since $B_N=W-y-N$ is near-tight. Its options based on $N$ belong to $B$ since an option has only one edge in $J$. $\square$

For any such $N$ and any option on $M$, no maximum packing of $B$ can avoid $N$ and the two marks. Otherwise we can append the option and the $m$ triangles at $y$ on $N$. This test works for any matching of size $m$ disjoint from $M$, even if chosen without using $C$.

## 3. An unavoidable edge of the smaller graph

**Lemma 4.** If $B$ has an edge $g$ in every maximum packing, then the unclassified triangle component of $W$ is a five-wheel.

**Proof.** By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $F=B-g$ is classified. Some triangle of $B$ on $g$ has both its other edges on no triangle of $F$. Call each such triangle a free page of $g$. It may be packed with all the units of $F$. Each unit sees at most one edge over all the pages, by the first rule of Section 2 applied to the absent base $g$.

Take a minimum cover of $B$ by paying $g$ and the edge of $J$ in each unit of $F$ that has one, extending these payments to minimum unit covers. This works since each unit sees at most one such edge. Lemma 3 gives a matching $N$ entirely on the pages of $g$ and missing $g$ itself. Each matching edge therefore uses exactly one endpoint of $g$. Both endpoints cannot belong to $A$, since a page with two edges in $J$ is impossible. Hence $m=1$. Write $M=\lbrace e\rbrace$ and $e=ab$. By bipartiteness and Lemma 3 the edges of $J$ form a star with at least two edges. There may also be isolated vertices.

Consider any free page $P$ of $g$ for which some edge $f\in E(J)\setminus\lbrace e\rbrace$ is outside $P$. Every option for $e$ must meet $P$ in an edge. Otherwise use $f$ at $y$, this option and $P$, with the units of $F$ avoiding $f$ and the option's marks by the second rule. This gives $h+1$ triangles.

All these options meet $P$ in the **same** edge. Indeed only one endpoint of $e$ can lie in $P$, say $a$. If two distinct tips $p,q$ occur, then $bpq$ is a triangle in $B$ sharing $pq$ with $P$. Both tips are outside $A$, whereas $g$ has an endpoint in $A$, so $pq\ne g$. Nor can $bpq$ use $g$, since $b$ lies outside $P$. This is contrary to freeness. Thus the option is unique. Its shared edge with $P$ is not $g$, by Lemma 3 and a minimum cover paying $g$.

There can be at most one free page satisfying this test. In fact if two did, the unique option would share a different edge other than $g$ with each. Its two marks meet at its tip, which would have to be an endpoint of $g$, since the two pages intersect in $g$. The other endpoints $a,b$ would then be the two page tips. They would both see the endpoint of $g$ in $A$, forming a triangle in $J$ with $ab$.

There must also be a free page **failing** this test. Otherwise the unique free page could be covered by its common edge with the option, absorbing all other pages by the minimum unit covers of $F$. This would give a minimum cover of $B$ meeting every option, contrary to Lemma 3. Consequently $J$ has just two edges $e,f$ and $f$ belongs to a free page $P_f$. There is only one such page since $f\ne g$. There must be another free page $P'$. Otherwise pay $f$ instead of $g$ and absorb all the other pages into minimum unit covers, contradicting Lemma 3 because no matching remains in $J-M-C$.

Label the star $e=ab$, $f=ac$. The edge $g$ shares just one endpoint with $f$. It cannot share $c$, for then $P'$ misses $a$ and can only meet the option through $b$, forcing $bc\in J$. Hence $g=ad$, and $P'$ contains $a,d$ and the unique option tip $p$. Indeed $P'$ cannot contain $b$ since $ab$ is absent in $B$, and the common edge with the option is not $g$. The five triangles

$$
yab,\quad yac,\quad acd,\quad adp,\quad abp
$$

are the five-wheel centered at $a$.

No further page $adq$ exists. If it did, pack $yac,abp,adq$ with the units of $F$. Each unit sees at most one edge of $adq$ and only $bp$ is possible from the first two triangles, since the other old edges are free. An opposite-edge conflict with $bp$ in a four-clique would require $aq$ or $dq$ there. The first would put $a,b$ in the same clique and the second would put $p,d$ there, impossible since $ab$ is absent and $pd$ lies on no triangle in $F$. Thus all these packings coexist, giving $h+1$ triangles.

Finally $bp$ cannot belong to a unit of $F$. We could then pay $bp$ in that unit and cover the remaining wheel faces with the two spokes $ay,ad$, giving a cover of $W$ of size $2h-2$. This accounts for all triangles of $W$ and proves the lemma. $\square$

## 4. The smaller graph with clique rank one short

**Lemma 5.** Suppose $B$ has no unavoidable edge. Then $r(B)\le\nu(B)-2$.

**Proof.** Suppose on the contrary that $r(B)=\nu(B)-1$. We use the classification argument in [Section 2 of the clique packing gap proof](paired-rank.md). That proof uses the hypothesis about deleting a packed triangle only to exclude a star of attachments on a central four-clique. Here we retain that case. More precisely choose a collection of units of rank $r(B)$. The proof there uses only this rank, the cover number and the absence of an unavoidable edge to obtain the following possibilities for the unique unclassified component.

1. A four-clique $D$ with a unit $U_l$ attached along each edge $l$ of a nonempty star in $D$.
2. A five-clique $D$ with a unit $U_l$ attached along a single edge $l$.
3. A five-clique missing one edge.

Indeed when the external triangles are the four faces of a four-clique, its contacts must be in distinct units with no opposite contacts, as proved there. There must be some contact or this would be a classified component. A pairwise intersecting nonempty family of edges is a star or a triangle. If three contacts form a triangle, include each in a minimum cover of its own unit. Together these edges meet all four faces of $D$, so the unit covers give $\tau(B)\le2r(B)$, a contradiction. No exclusion involving deletion of a packed triangle is needed for the resulting list. In the first two cases each attached unit meets $D$ exactly in its attachment edge, and any two attached units meet only at the shared endpoint of their attachments. There are no other triangles in the component.

Choose a minimum cover of $B$, paying the edge of $J$ when present in each isolated unit. For the third shape we can pay **all** its edges of $J$ as well. Write $i,j$ for the nonadjacent vertices and $a,b,c$ for the others. If $A$ contains two of $a,b,c$ it misses $i,j$ and we pay $ab,bc,ca$. If it contains only $a$, say, pay $ai,aj,bc$. The case of none is immediate. These choices contradict Lemma 3, so only shapes 1 and 2 remain.

We next choose the cover on $D$ and its attachments to leave only a star of edges of $J$ available. Pay an attachment edge $l$ in a minimum cover of $D$ and also in a minimum cover of $U_l$. In every other attached unit pay its edge of $J$ if present. The total is optimal since it saves one on the sum of the separate costs. A four-clique cover consists of two opposite edges, while a five-clique cover may contain any two prescribed edges, by partitioning its vertices into a triple and a pair.

When $D$ contains an edge of $J$, choose the cover of $D$ to include this edge along with $l$ when possible, varying $l$ as needed. Similarly in $U_l$ put its edge of $J$ into the cover with $l$ when possible. Only the following edges of $J$ in triangles of $B$ can still be unpaid.

* An edge of the four-clique $D$ distinct from and incident with every attachment edge.
* An edge in $U_l$ when $U_l$ is a four-clique and the edge is distinct from and incident with $l$.

If both occur, they meet at the same endpoint of $l$, since the edge in $D$ already accounts for all vertices of $A$ in $D$. Thus Lemma 3 gives $m=1$. Write $e=ab$ for the edge of $M$ and choose the remaining matching edge $f=ac$ from that lemma. The two edges meet since $J$ has matching number one. The vertices $b,c$ are nonadjacent by bipartiteness.

Take an option $abp$. We will avoid $f,ap,bp$ in a maximum packing of $B$. Isolated units permit this by Section 2. Inside $D$ we can pack one triangle for a four-clique or two for a five-clique, with a full packing in each attachment provided it avoids its attachment edge when used by $D$. Together these give the required packing number. We check the three possible positions of $f$.

* Suppose $f$ belongs to $D$. Every attachment meets $f$, so no attached unit can contain $b$ since it sees neither $a$ nor $c$ in $B$. Take the face of $D$ missing $a$. In any attached unit a mark $ap$ meets the attachment edge at $a$. Hence that unit can avoid both.
* Suppose $f$ belongs to $U_l$ with $a$ on $l$. In $U_l$ take the face missing $a$. It avoids $f,l$ and any mark in that unit. The vertex $b$ is outside $D$. Any mark $ap$ in another attached unit meets the attachment and can be avoided with it. If $ap$ is in $D$, avoid $ap$ there. In this case any mark $bp$ in an attachment meets its attachment edge at $p$ and gives no further restriction. Otherwise at most one attachment edge may have to be avoided in $D$ due to a mark $bp$ in its unit.
* Suppose $f$ belongs to $U_l$ with $c$ on $l$. Then $a,b$ are outside $D$. Avoid $l$ in $D$, and take the face missing $a$ in $U_l$. No other attached unit contains $a$, since it already meets $U_l$ at a vertex of $D$. At most one further attachment edge may need to be avoided in $D$ due to a mark $bp$. This is possible since attachment edges meet.

In each case a packing as required exists. Adding $yac$ and $abp$ now gives the forbidden augmentation from Lemma 3. $\square$

## 5. A five-wheel in the smaller graph

**Lemma 6.** The unclassified component of $B$ is not a five-wheel.

**Proof.** Suppose this component is a five-wheel $D$ with center $d$. There is no rim chord in $B$, since it would form a triangle with $d$ sharing two wheel spokes. Pay the edge of $J$ in each isolated unit that contains one, extending to a minimum cover there. Lemma 3 now gives a matching $N$ of size $m$ inside $D$. If $d\in A$ then any rim vertices in $A$ are independent on the rim by bipartiteness of $J$, so $m=1$ and the matching consists of a spoke. Otherwise $N$ contains one or two rim edges.

The wheel has a packing of size two avoiding $N$. A forbidden spoke removes two consecutive faces, leaving two nonconsecutive faces available. One or two forbidden rim edges leave at least three faces, again including two nonconsecutive ones. Thus every option on $M$ must have a mark in $D$, by the packing test and the second rule of Section 2.

Fix $ab\in M$. If both endpoints belong to $D$, they are nonadjacent rim vertices since $ab$ is absent in $B$. Any option with a mark in $D$ has tip in $D$. The two possible tips are $d$ and the common rim neighbor. Writing the rim in order $a,p,b,c,u$, we pay $ad,pb,cd$. This is a minimum cover of $D$ meeting both possible options, contrary to Lemma 3.

At least one endpoint of $ab$ belongs to $D$, since an option exists and meets $D$ in an edge. Suppose only $a$ belongs to $D$. All tips of options belong to $D$ and are adjacent to $a$. They are independent in $D$ since two adjacent tips would place $b$ in the same triangle component. If $a=d$, there are at most two tips. Any one or two spokes extend to a minimum cover of the wheel. Indeed after two spokes are paid, the other three rim vertices induce at most a two-edge path, covered by one further spoke. This again contradicts Lemma 3.

If $a$ lies on the rim, each tip is its rim neighbor or the center. A single mark in the wheel can be paid in a minimum cover. For a rim edge pay that edge and two spokes covering the remaining four-edge path. So there must be two tips and by independence they are the two rim neighbors of $a$. Both are outside $A$. This excludes a matching of two rim edges in $N$. Thus $m=1$ and the sole edge of $N$ meets $ab$, forcing it to be the spoke $ad$. The two wheel faces using either rim edge at $a$ are then both lost already to $N$. Hence a packing avoiding this spoke also avoids the wheel mark of either option. The other mark is outside the wheel and poses no problem in any isolated unit. This contradicts the packing test and proves the lemma. $\square$

Lemmas 2 to 6 prove Theorem 1. $\square$

## 6. Consequences and limits

Call a triangle component exceptional here if it is near-tight, has $r\le\nu-2$ and is not a five-wheel. Any exceptional component in a graph satisfying the joint assertion hereditarily contains an exceptional subgraph in which every vertex has nonbipartite link. Indeed apply Theorem 1 and discard all edges outside the unique unclassified component after each reduction. The packing and rank of every classified component removed in this step are equal. Every unit lies in one triangle component, so removing these components preserves the gap. The process must stop as the graphs shrink.

**Corollary 7.** Suppose a graph satisfies the joint assertion hereditarily and has a vertex deletion order using bipartite links until each triangle component of the remaining graph has packing number at most two. If the original graph is near-tight, either its rank is one short of its packing number or its only unclassified component is a five-wheel.

**Proof.** Otherwise take the exceptional subgraph with all links nonbipartite. None of its vertices can have been deleted, by considering the first one. It lies in one of the remaining triangle components. Thus it has packing number two and clique rank zero. It is four-clique-free, so [Lemma 2 of the near-tight elimination proof](near-elimination.md) gives a five-wheel, a contradiction. $\square$

This reduces the proposed classification to graphs with odd cycles in all links, including graphs containing large cliques. No classification in that remaining case is asserted.

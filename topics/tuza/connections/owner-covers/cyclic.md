# Choosing switches around cycles of pageless owners

[Reviewed](cyclic-review.md) partial theorem for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC. No Lean or Rocq verification or priority claim.

See the [examples, checks and related work](cyclic-checks.md).

## 1. Why cycles matter

In the [ordered switch argument](layers.md), a route through an earlier leg transfers a request to an earlier owner. An order forces the first owner to have ordinary pages. Here every owner can be pageless. We match requests at once. The essential point is that three edges of an actual triangle can spoil fewer options than three arbitrary requests.

As in [the unit setup](../packing-units/units.md), fix a maximum packing of $k$ edge-disjoint triangles in a finite simple graph $G$. Its members are owners. An edge in none is unused. A unit is a four-clique containing one owner or a five-clique containing two owners with all remaining edges unused. The owners outside all units are exceptional. Let $R$ be the graph after removing the edges of all exceptional owners. A residual page on an exceptional edge is a triangle using that edge and two edges of $R$.

Choose disjoint families of exceptional owners.

* At each member of $S$ designate one edge as base and call the others legs. Require that neither leg have a residual page. There may be no page on the base either.
* At each member of $D$ require pages only on one base and fix two distinct ordinary pages there. These pages have both sides other than the base unused.
* Each member of $X$ has type 3, with a unique common tip supplying a page on every edge. The edges joining the tip to its owner are spokes. Mark a position of the owner when its opposite spoke is packed. Owners with at least two marks form the core.

Write $s=|S|$ and let $m$ count exceptional owners outside these families. As in [the ordered theorem](layers.md#2-additional-owners-and-units), let $h$ count the distinct legs of $S$ that occur in a triangle with two marked positions from different core owners.

Use routes as in the ordered argument, but **without any order** on $S$. A route is a triangle on a designated base in $S$. One other side is a designated unused edge, its anchor. The remaining side, its target, is an unused edge or a leg of any owner in $S$. The route must differ from its own owner. List distinct routes in each row, one row per owner of $S$.

Require the following.

1. No edge is both an anchor and a target. Each anchor occurs just once across all lists.
2. All unused route sides lie outside units, the spokes at $X$ and the two fixed ordinary pages at each member of $D$.
3. Each row has at least $d$ choices and each target occurs at most $d-1$ times, for some integer $d\ge3$.

**Theorem 1.** Under these hypotheses,

$$
\tau(G)\le 2k+m-s+\frac h2 .
$$

The bound is strict if $D$ or $X$ is nonempty. In particular, if the whole packing is $S$, just the $k$ bases cover the graph. Then $\tau(G)=\nu(G)=k$.

The hypotheses are local incidence conditions. They give no bound on the number of interactions not used as routes.

## 2. Avoiding a triangle

Consider a triangle $T$ containing at least one leg of $S$, no chosen base, and no edge of an unchosen exceptional owner. It cannot have two edges in $R$ since that would give a residual page to the listed leg.

**Lemma 2.** There is a simultaneous choice of one route at each member of $S$, all pairwise edge-disjoint and avoiding $T$.

**Proof.** Forbid options whose target or anchor belongs to $T$. At most one route in the entire system can be forbidden by an anchor, because $T$ has at most one unused edge and the anchors are private.

In any one row, at most one option is forbidden by a target. To prove this, let the base be $ab$ and suppose two targets occur on $T$. Their route tips $u,v$ are distinct and outside $a,b$. Targets $au,bv$ would be disjoint, whereas two edges of a triangle meet. Hence we may take the targets to be $au,av$, so $T=auv$. The anchors $bu,bv$ are unused.

If the third edge $uv$ belonged to $R$, it and the two anchors would form a triangle in $R$. By [the unit lemma](../packing-units/units.md) it would lie in a unit, which the anchors avoid. If $uv$ is a leg of $S$ or $D$, then $buv$ gives it a prohibited residual page. If $uv$ belongs to a type 3 owner in $X$, the [tip lemma](../packing-units/path.md) forces $b$ to be its tip. This would make the anchors forbidden spokes. These possibilities exhaust the third edge, proving the assertion.

Thus any $q>0$ rows retain at least

$$
dq-q-1=(d-1)q-1
$$

options. Each target is counted at most $d-1$ times. Since $d-1>1$, the remaining targets number at least $q$. Hall's theorem gives distinct choices of targets for all rows. Each chosen route consists of its own base, its private anchor and its matched target. No target is a base or an anchor. This proves the lemma. $\square$

## 3. Combining the simultaneous choices with the other owners

For $T$ as in Lemma 2 take the matching for this specific triangle. Replace all of $S$ by the matched routes. Every edge of the routes outside the original listed positions is unused and so cannot conflict with the original packing outside $S$.

Apply the case analysis of [the ordered switches](layers.md#4-which-triangles-can-still-use-a-listed-leg). In each case that analysis proposes adding $T$ and restoring any participating owners of $D$ or $X$ by ordinary pages or tip pages. It may change unit packings. The only function of the ordered release in that analysis is to avoid the edges of $T$ and these other changes. The matched routes avoid $T$ by Lemma 2. These other changes use only positions of $D$ or $X$, unused sides of the specified pages, spokes at $X$, and unit edges. None can be a listed leg or a base in $S$, and the second route hypothesis excludes all of them as unused route sides. Hence precisely the same packing increases apply here.

Consequently the only surviving possibility uses two marked positions of owners in $X$ besides the listed leg. [The cover argument](layers.md#5-paying-only-for-the-remaining-interactions) now gives Theorem 1, including strictness. If the whole packing is $S$, no surviving possibility exists and the bases alone suffice. $\square$

## 4. Variable loads

The same conclusion holds with a fractional version of hypothesis 3. Give each option a weight in $[0,1)$ so the total weight at any target does not exceed one. In each row require that removing any one option leave weight at least one. Equivalently the total in the row must be at least one more than its largest weight. Use nonempty rows.

After the target prohibitions each row still has weight at least one, by the proof of Lemma 2. Removing the single anchor prohibition costs strictly less than one in the entire system. Thus any $q$ rows retain total weight strictly greater than $q-1$. At least $q$ remaining targets are needed, so Hall applies again. Uniform weights $1/(d-1)$ recover the original statement. This version permits a target used arbitrarily often to support rows with many other options.

## 5. A family with no ordinary page anywhere

Take any finite simple $r$-regular graph $B$ with $r\ge3$ and no cycles of length three or four. Retain the vertices and edges of $B$. For each edge $e=uv$ add a fresh vertex $w_e$ adjacent to $u,v$ and to every other neighbor of $u$ or $v$ in $B$. Add no further edges. Pack $uvw_e$ with base $e$ for each $e$.

The only triangles are the packed ones and, for each base $uv$, the triangles $uvw_f$ with $f$ another edge of $B$ incident to $u$ or $v$. Indeed a triangle contains exactly one new vertex $w_f$, since they are independent and $B$ is triangle-free. Among the neighbors of $w_f$, the only edges of $B$ are incident to an endpoint of $f$. Any other would produce a triangle or a four-cycle with $f$ or one of its endpoints. Thus the bases cover the graph, so the packing is maximum. There is no four-clique since the neighborhood of a new vertex induces a subgraph of $B$. Each nonowner triangle has exactly two packed edges. Every owner is pageless even before deleting unit edges.

Use all the other triangles on a given base as routes. For $f=uz$ and base $uv$, the anchor is $vw_f$ and the target is the leg $uw_f$. The anchor cannot be used at any other base, since $v$ is adjacent to only one endpoint of $f$ in $B$. The case $f=vz$ is symmetric. Each row has $2(r-1)$ choices and each target has load $r-1$. Hence Theorem 1 applies, whereas no ordering of this packing could initiate the ordered switch rule. The direct proof of optimality in this family is included to check the maximum packing hypothesis independently.

For example, let the vertices of $B$ be the points $(x,y)$ and the nonvertical lines $(a,b)$ over the residues modulo a prime $r\ge3$, joining them when $y=ax+b$. Every vertex has degree $r$, the two parts are independent, and two distinct points lie on at most one of these lines. This gives unbounded degree, order and target reuse.

## 6. Combining ordered and cyclic blocks

Here is a different test which also works for arbitrary requests. Keep private anchors and the disjointness of anchors from targets. Partition the listed owners into ordered blocks. Each target is unused or a leg in its own or an earlier block. Fix a positive integer $p$.

**Proposition 3.** The release conclusion of [Lemma 1](layers.md#1-a-local-packing-change) holds for $p$ arbitrary requests if every block satisfies one of the two conditions below.

* It is a singleton with at least $p$ choices.
* For every $q>0$, any $q$ rows in the block together have at least $q+p$ distinct targets.

Consequently the mixed cover theorem of [the ordered argument](layers.md#2-additional-owners-and-units) holds with these blocks for $p=3$ under its cleanliness hypothesis and $p=8$ without the cleanliness hypothesis. No assumption on residual pages at the listed legs is needed for Proposition 3.

**Proof.** Process blocks from last to first with at most $p$ live requests. A singleton of the first kind uses the original one-row rule. At a block of the second kind forbid each option using a requested target or anchor. Each request costs at most one element of the target neighborhood of any row set. This holds even for a shared target because all deleted occurrences refer to a single physical edge. In the anchor case there is only one occurrence. Hall's theorem therefore gives a matching of all rows in the block.

Activating the entire matching might pass too many requests to earlier blocks. Instead activate only owners with requested legs and follow the matching. Whenever an active row targets a leg at another owner of this block, activate that owner too. Stop when the active set is closed under this rule. Make the matched moves there, and retain the old triangles of the inactive owners. By closure no inactive leg is used by an active row. All used targets in this block avoid the original requests and are distinct, and each used anchor is private.

Erase the requests for legs of the current block. Add each target used by an active row that lies outside the block. There are at most as many such exits as there were initially requested owners of this block. Indeed from each such owner the matching gives just one succession of moves, which either leaves the block or eventually repeats an owner. The closure is the union of these walks, even when walks merge. This proves the bound on live requests at every step and thus the arbitrary-request assertion. The mixed consequence follows by substitution in the ordered proof. $\square$

In the clean setting with $p=3$, the **last** block may instead satisfy the weight condition of Section 4 provided that no listed leg has a residual page. Then one obtains the mixed cover conclusion, without asserting release for arbitrary triples of edges. At that block the only possible requests arise directly from the demand triangle, not from later switches. Apply Lemma 2 with the weights, then activate the closure exactly as above. Earlier blocks use the arbitrary-request rule.

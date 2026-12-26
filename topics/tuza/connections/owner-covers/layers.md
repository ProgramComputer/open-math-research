# Releasing edges through a sequence of pageless owners

26 December 2026 UTC. [Reviewed](layers-review.md) partial result for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification or priority claim.

The [examples](examples.md) explain the depth and request bounds. A [separate reviewer](extension-review.md) checked the eight-route extension. See also the [cyclic proof](cyclic.md).

## 1. A local packing change

Fix a maximum packing of $k$ pairwise edge-disjoint triangles in a finite simple graph. Call its triangles owners. An edge is unused when it belongs to none of them. Designate an ordered list of distinct owners $A_1,\ldots,A_s$. In each designate one edge as the base. Call the other two edges legs. These choices need no page assumption.

A **route** at $A_i$ is a triangle on its base with one side an unused edge designated as its anchor. The other side, its target, is either an unused edge or a leg at some $A_j$ with $j<i$. Supply distinct routes at each owner. Use every anchor just once across the lists, and never as a target. Different owners may have the very same targets. In particular there is no requirement of distinct representatives for their target sets. Within one list the sides of different routes are disjoint as edges because their third vertices differ.

**Lemma 1.** Suppose each owner has at least $d$ routes. Let $F$ contain at most $d$ edges, each an unused edge or a listed leg. By changing just the listed owners one can avoid $F$ in a maximum packing. All listed bases remain packed.

**Proof.** Consider the owners in decreasing index order. Initially the requested edges are those of $F$. A request for a leg asks its owner to move. A request for an unused edge asks every move to avoid it. When a later move needs an earlier leg for its target, we request that leg too.

If the current owner has no requested leg, retain it. Otherwise delete the requests for its legs. At most $d-1$ requests remain, hence at most $d-1$ routes here are blocked by them. Choose an unblocked route and replace this owner by its triangle. Insert a request only for its target. The number of live requests never exceeds $d$. The anchor needs no request, since no other route uses it.

To see why the forgotten requests are safe, no lower-index route can use the current legs. All earlier targets used so far that are still accessible are on the request list. Initially forbidden unused edges are on the list for the whole process. An original owner retained earlier in the procedure cannot meet the new route in an edge, by the direction of the targets. These facts ensure that the result is a packing, has the original size, and avoids $F$. $\square$

A selected owner may have **no ordinary page** in the initial packing, meaning no triangle uses one of its edges and two unused edges. In that case every route uses a leg at a previous owner. The move at one owner can force an arbitrarily long sequence of moves, but it creates at most one new request at a time.

**Corollary 2.** If every packed owner is listed and has at least three routes, the bases alone cover every triangle. Thus $\tau(G)=\nu(G)=k$.

**Proof.** Otherwise the three edges of an uncovered triangle could all be avoided in a maximum packing. Adding the triangle would increase its size. For the reverse inequality every cover must meet each member of the packing. $\square$

This uses the maximum packing hypothesis even for triangles with no unused edge. It need not be possible to switch all the owners to routes at once.

## 2. Additional owners and units

Use the [packing notation](../packing-units/units.md). A unit is a four-clique with one owner or a five-clique with two owners and all its other edges unused. The exceptional owners are the owners outside units. Remove all exceptional edges to obtain $R$. In what follows, a page on an exceptional owner has its two other sides in $R$. An ordinary page has both sides unused. A type 2 owner has pages only on one active base, and a type 3 owner has three pages at a common tip. The remaining exceptional owners have no page. These are the [residual page numbers](../packing-units/interactions/expansion.md).

Choose disjoint families of exceptional owners.

* $S$ is the ordered list of Section 1 with $s$ members.
* $D$ consists of type 2 owners with two or more ordinary pages. Use their active bases, and their two other positions as legs.
* $X$ consists of type 3 owners.
* There are $m$ other exceptional owners.

For the three-route condition, call the lists **clean** if their unused sides lie outside all units, all spokes to tips of $X$ and the sides other than the bases of two fixed ordinary pages at each member of $D$. Here a spoke joins an owner vertex to its tip. No such separation is needed under the larger route bound below.

At each owner in $X$ mark a position when the opposite spoke is packed. An owner in $X$ with at least two marks is a core owner. There is at least one mark, since otherwise the owner and tip form a unit. Let $h$ count the distinct legs of $S$ that occur in a triangle with two marked positions of distinct core owners.

**Theorem 3.** Assume either that the lists are clean and have at least three routes per owner, or that they have at least eight routes per owner. Then

$$
\tau(G)\le 2k+m-s+\frac h2 .
$$

If $X$ or $D$ is nonempty, the bound is strict. In particular $h\le 2s$, so the full factor two follows when $m=0$. The result permits arbitrarily many contacts between the chosen families. Without core owners every member of $S$ saves a full purchase, independently of depth.

## 3. Why local changes can be combined

We use the following [unit rules](multiple.md#1-local-conventions). Distinct owners intersect in at most one vertex. Each packed edge of $R$ is packed in a unique unit. To free a residual edge, change that unit if necessary. Two incident residual edges can always be freed together. When packed in two units, any shared conflict edge is incident to their common vertex, and one of the units can avoid it as well. A unit can avoid any two incident edges. Distinct units through different vertices of a type 3 owner cannot share an edge since those vertices have just one common residual neighbor by [the tip lemma](../packing-units/path.md).

For a proposed packing increase that uses legs from $S$, first prepare all its other changes. None changes a member of $S$. Include in $F$ each listed leg needed in the increase. Also protect all originally unused edges used by the new triangles, including edges used in any repacked units. Edges used by unchanged members of the packing need no protection, since no route uses such an edge outside $S$. It suffices to protect unused edges that could occur on the routes.

For clean lists, only the original demand triangle itself can contribute an edge needing protection, since the other changes use only the stated pages and units. This costs at most three requests. For the general case, suppose a change needs $r$ residual edges, of which $u$ were originally unused. As observed in the independent review, we can limit the number of newly occupied unused edges to two per prescribed packed edge.

In a four-clique every replacement uses at most two new edges. In a five-clique a change to free two packed edges costs at most four new edges. With just one prescribed packed edge, the changes below may require avoiding one additional incident unused edge. This can be a second prescribed edge that was already unused, an edge shared by two changed units or a side of an ordinary page. No change below requires two of these additional avoidances at the same unit. Label the original faces $012,034$. Up to symmetry prescribe $01$ or $12$ and avoid also $13$. These are all possibilities since no unused edge contains the center $0$. For the first choice pack $034,124$, and for the second pack $014,023$. Each uses only two initially unused edges.

Thus the number of requests in addition to the listed legs is at most

$$
u+2(r-u).
$$

After applying Lemma 1 all prepared changes are compatible with the changed list. The actual graph and packing before any changes are used afresh for each argument below.

## 4. Which triangles can still use a listed leg?

Consider a triangle using a listed leg, no selected base, and no edge of an exceptional owner outside the three selected families. We show that the other two edges have to be marked positions of two distinct owners in $X$. In each forbidden case we insert the triangle itself, restore any owners of $D$ and $X$ that supplied its edges, and keep the rest of the packing at its original size by Section 3. This would increase the packing by one.

**No edge of $D$ or $X$.** The other two positions are listed legs or residual edges. At most two residual edges need to be freed. If there are two they meet. Use the unit rules. This takes at most five requests, counting the listed legs. In particular, no listed leg can have a page in $R$.

**One position of $X$ and none of $D$.** Write the triangle as $abc$, the type 3 owner as $abx$ with tip $t$, and take $ac$ as a listed leg. The last edge $bc$ is residual or another listed leg. Use $axt$ for the owner. The tip differs from $c$, since $at$ is in $R$. Free the spokes $at,xt$ and, if needed, the connector $bc$. They are at different vertices of $abx$, so their units are separated. No one of these residual edges can belong to the unit needed for another, since a unit contains at most one vertex of $abx$. At most $1+6=7$ requests are needed with a connector, and $2+4=6$ without one.

**One leg of $D$ and none of $X$.** Use one of the two ordinary pages of its owner. The only possible other residual edge of the triangle is a connector. If this connector was unused, at most one of the two pages uses it. If it was packed, at most one page has a side in the unit that packs it, by [the ordinary page observation](multiple.md#1-local-conventions). Choose the other page, freeing the connector if needed. With or without a connector, at most five requests suffice.

**Two legs of $D$.** We need only two edge-disjoint ordinary pages, one at each of their owners. Let the two bases be $B,C$. If they share a vertex, take distinct tips. Each tip is outside both bases, since a tip on one base cannot lie at the other end of the second base when the bases meet. If the bases are disjoint, the pages can share an edge only when each tip belongs to the opposite base. This can be prevented unless both ordinary tip lists consist of the two opposite endpoints. In that case all four edges between the bases are unused. The two owners meet at a vertex of the demand triangle. If this is the apex of both, their union is a five-clique unit, contradicting exceptionality. If the common vertex belongs to one base, its edges to the endpoints of the other base are owner edges, again impossible. The count is at most five requests.

**One leg of $D$ and one position of $X$.** Write the owner at $D$ as $v:bc$ with base $bc$ and the leg as $vb$. Write the type 3 owner as $paf$ with tip $t$, where $p=v$ or $p=b$ is the common endpoint and $pa$ is the position used. Use $pft$ and one ordinary page $bcs$ of the first owner.

* For $p=v$, neither $b$ nor $c$ is adjacent to $t$ in $R$, by absence of pages on $vb,vc$. Thus the units of $vt,ft$ cannot use the sides $bs,cs$.
* For $p=b$, choose $s\ne t$. A unit of $bt$ misses $c$ and can avoid $bs$ at the same time as $bt$. A unit of $ft$ misses $b$ and also $s$, since $s=f$ is precluded by the owner edge $bf$, and $fs$ in $R$ would give another common neighbor on $bf$.

The two units are separated. The two prescribed spokes and the ordinary sides are distinct. There are at most $1+4+2=7$ requests.

**Two positions of $X$.** Write the triangle as $ijd$ where $jd$ is the listed leg. The owners at $ij,id$ are $ijx,idf$, with tips $t,v$. The tips differ since $jd$ has no page. Each is outside the vertices of both owners because it is adjacent in $R$ to $i$.

Use the two pages $ixt,ifv$. The two incident spokes $it,iv$ can be freed together. Their units are separated from all units needed at $x,f$. No unit can contain both $xt$ and $fv$, since $xv$ in $R$ would give a second common neighbor on $ix$. Consequently if either of $xt,fv$ were unused, both could be freed by changing at most one further unit. In that case at most $1+1+6=8$ requests suffice. This rules out an unmarked position, as required.

## 5. Paying only for the remaining interactions

Start with the [two-page cover](multiple.md#5-the-cover) for $D$ and $X$ while treating $S$ as unchosen. Its expected cost is at most $2k+m+s$, strictly smaller when $X$ is nonempty. If there are no type 3 owners, use ordinary minimum unit covers and the same independent fair vertex bits for the legs of $D$. If $D$ is nonempty in this last case the cut is nonconstant in cost, since making all bits equal pays all its legs.

Replace the three positions of each owner in $S$ by its base and, among the $h$ listed legs counted in the theorem, all uncut ones. Every triangle formerly hit only by a released leg meets the conditions of Section 4. Its two other positions are marked. If either is from a one-mark owner then it is already paid. Otherwise both are in the core, where every uncut position is paid. At least one edge of the triangle is uncut in the common cut. This establishes coverage pointwise. The expected change is $-2s+h/2$, with no independence assumption on the different purchases. When $X$ is empty we have $h=0$, so the strict improvement from a nonconstant cut if $D$ is nonempty still applies. This proves Theorem 3. $\square$

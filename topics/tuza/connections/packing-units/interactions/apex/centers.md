# Deferred clique covers at several shared edges

24 December 2026. Reviewed extension of [the one-edge grouping argument](overlap.md). [Independent review](../apex-review.md). No Lean or Rocq verification or priority claim. [Sources](sources.md).

**Theorem.** Use the same maximum packing and common vertex $v$ as in [the grouping argument](overlap.md). Disregard units containing fewer than two active endpoints. In the remaining family choose some units as centers. Assume

1. centers are pairwise edge-disjoint,
2. each other unit, called a leaf, shares just one distinct edge with the rest of this family, and
3. each shared edge belongs to at least two leaves.

Then $\tau(G)\le2\nu(G)$. A center may share a different edge with each group of leaves. Units sharing no edges must be centers. The earlier grouping theorem is recovered by taking the isolated units as centers.

### Disregarding units with few active endpoints

Buy the two spokes of every inactive base. A unit with no active endpoint can be covered arbitrarily and its packing left unchanged. A unit containing only one active endpoint $p$ can also be left unchanged. Indeed any page on its base $pp'$ meeting this unit in an edge uses $px$ with $p'x$ present. Two such tips $x,y$ in the unit would give the residual triangle $p'xy$ in another unit containing the edge $xy$. Thus $xy$ is unused. There are at most two possible tips since unused edges contain no triangle. A four-clique has at most one packed edge $px$ among them, since if both $px,py$ were packed then so would be $xy$. A five-clique admits a minimum cover containing any two edges. Buy every such packed edge in a minimum cover of the unit.

The same step may be repeated before forming the center and leaf family. When all old pages of a base have been hit by cover payments, buy both its spokes and discard it. When a unit meets fewer than two remaining active endpoints, buy the required packed page edges in a minimum cover and discard that unit. A discarded unit cannot contain a cross between endpoints that remain active. All subsequent repackings are compatible with its unchanged packing, since common edges are unused.

### Initial payments and packing rules

On every leaf sharing $ht$ buy the split cover with one part $\lbrace h,t\rbrace$. Defer every center cover. As in [the grouping argument](overlap.md), buy both spokes if all old pages are covered. For each remaining base, first choose an old page unpaid by these clique purchases. Then buy the base. Remove one member of each reciprocal pair of choices, buying both its spokes with the remaining two payments on that pair. Buy the spokes to all retained chosen tips when present. For a tip chosen by $d_x>0$ retained bases reserve at least $d_x-1$ payments as before. If a chosen tip is an endpoint of a shared edge, use one duplicate leaf payment to buy the other endpoint's $v$-spoke if that endpoint belongs to a retained base and the spoke is unpaid.

It suffices in place of assumption 3 that there is at least one leaf per shared edge and the number of additional distinct spokes needed in this last step is at most the number of duplicate payments in the initial leaf covers. For example no charge is necessary for edges with both endpoints outside the active pairs. This is a sufficient condition on the actual choices.

Consider a still unpaid triangle $vac$ on distinct retained bases $ab,cd$ with chosen tips $x,y$. As before $x\ne c$, $y\ne a$. Each of $ax,bx,cy,dy,ac$ avoids all payments so far. The page edges were chosen after the initial clique purchases, and none is a base or a $v$-spoke. In the remaining family each belongs to at most one unit, since shared edges have been bought. Every such edge assigned to a leaf crosses its split. A discarded unit might contain one of these edges, but its packing avoids the edge by construction.

Assignments are residual edges to be avoided by repacking. A unit can avoid two incident edges. A leaf with one crossing assignment can avoid both it and the shared edge. A leaf with two incident assignments $ac,ax$ can use its shared edge without conflict whenever every other unit through that edge is unchanged. Indeed the other units avoid the shared edge in their original packing. The vertex $a$ must be shared in this situation, since otherwise $c,x$ would be the shared pair, with $x$ a chosen tip and $vc$ bought.

### Locating the obstruction

We prove that a center contains $a,c,x,y$. When $x=y$ the residual triangle $acx$ lies in a remaining unit, since $a,c$ are active. A leaf cannot contain its three unbought edges across a binary split.

First let $x,y$ be distinct and outside $\lbrace a,b,c,d\rbrace$. Try the new triangles $abx,cdy,vac$. If no unit sees one edge from each page, the only unit with two assignments can be the one seeing $ac$, say with $ax$. If this is a leaf, its common endpoint $a$ is shared as above. Every other unit through its shared edge contains $a$ and cannot contain $b$. Moreover $c,x$ are private in this leaf. No adjacent unit through the shared edge can contain $dy$. Indeed if it contained $y$, the edge $cy$ forces $y$ to be shared, since private vertices on opposite sides cannot be adjacent. But a shared $y$ on the shared edge through $a$ would have forced $va$ paid. Nor can one of those units contain $cy$, since $c$ is private. Hence all neighbors of the leaf through its shared edge have no assignments, and can stay unchanged. All other assigned leaves avoid their shared edges and the centers are independent. The augmentation is possible, a contradiction.

A unit $W$ with a page edge from each page contains $x,y$ and one endpoint from each pair. If the endpoints are $a,c$, then $W$ must be a center. In a leaf one of $a,c$ is shared, the other private, and the chosen tip of that private endpoint is shared, forcing the shared endpoint's spoke to be paid. If the endpoints are $b,c$ then the triangle $acx$ is in another remaining unit on $cx$ and $vc$ is paid. The choice $a,d$ similarly forces $va$ paid. The last possibility is that $W$ contains $b,d,x,y$.

It remains to treat the following two cases.

* A unit $W$ contains $b,d,x,y$ with the two tips distinct and outside both bases.
* One tip is on the opposite base. By symmetry write $y=b$. The other tip $x$ is outside the four vertices, since reciprocal pairs were removed.

In either case $bd$ is present. Try packing $vac,vbd,abx$. In the second case use the displayed labels. In the first case either ordering of the two bases works.

### Simultaneous repacking for the two disjoint crosses

The residual assignments are $ac,bd,ax,bx$. Only $bd$ may already be bought. No discarded unit has $bd$ packed, as it is a cross of active endpoints. Each remaining unit sees at most two assignments, incident when there are two.

If $bd$ belongs to several units, all such units contain $b,d$, so none sees $ac$ or $ax$. Each avoids $bd$ and possibly $bx$. All other leaves can avoid their shared edge except possibly a leaf seeing $ac,ax$. In that leaf $a$ is shared, $c,x$ private, and other units through its shared edge have no assignments since they cannot contain $b$. Those neighbors can keep their original packings.

Suppose $bd$ belongs to at most one remaining unit. If a leaf $F$ sees $ac,ax$, the same argument leaves all units through its shared edge unassigned. They can keep their original packings even if such a center also has to avoid an edge shared with another leaf. This is because the original packing avoids every shared edge at once.

Thus the only possible extra demand on a shared edge comes from a leaf $L$ containing $bd$. Write $e$ for this leaf's shared edge. No other leaf through $e$ needs the use of $e$. The only possible obstruction is its neighboring center $Q$, if present.

If $Q$ does not contain $ac$, its only possible assignment is $ax$ or $bx$. For $ax$, $a$ is private to $Q$ since $b$ lies in $L$. Also $b$ is private to $L$. The adjacency $bx$ forces $x$ on $e$, so $Q$ can avoid both $ax$ and $e$. For $bx$ the vertex $b$ itself lies on $e$, with the same conclusion.

If $Q$ contains $ac$, both $a,c$ are private to $Q$, and $b,d$ are private to $L$, by the missing bases. The case $y=b$ is impossible, since it gives the edge $cb$ between private vertices. In the other case the unit $W$ is $L$, by uniqueness on $bd$. Its vertices $x,y$ must both lie on $e$, because $ax$ and $cy$ join them to private vertices of $Q$. Hence $Q$ contains $a,c,x,y$, the desired conclusion.

Every case other than the identified center obstruction permits the augmentation. Therefore every unpaid cross belongs to a center containing both of its chosen tips.

### Finishing the cover

Apply [Paying all remaining crosses](overlap.md#paying-all-remaining-crosses) to the pairwise edge-disjoint centers. Each center can pay all edges among at most $|Q|-2$ unpaid endpoints. A center with more has $|Q|-1$ endpoints pointing to one common chosen tip. An additional endpoint spoke reduces the number by one. For each $x$ there are at most $\lfloor 2d_x/3\rfloor\le d_x-1$ such centers. Thus the reserved payments suffice.

### A cheaper test for the additional spoke payments

It suffices to charge a shared edge $cx$ with $x$ a chosen tip and $vc$ unpaid **only if an actual chosen page with tip $x$ has an edge in a leaf through $cx$**. All uses of the charge above have this property.

* For assignments $ac,ax$ in a leaf with $a$ private, the edge $ax$ of the chosen page is in that leaf.
* For assignments $ac,ax$ in a leaf with $a$ shared, a neighboring unit cannot have a chosen tip $y$ shared with this leaf when $cy$ is the other page edge and no unit sees both pages. Otherwise $cy$ is itself in the first leaf. In particular, the charge to $va$ in that paragraph is unnecessary.
* When $W$ contains $a,c,x,y$ and is a leaf, the page edge from the private endpoint to its shared tip is in the leaf.
* When $W$ contains $b,c,x,y$, the two units on $cx$ contain $bx$ and $ax$ respectively. At least one is a leaf since distinct centers are edge-disjoint. The other case is symmetric.

Here is one explicit sufficient budget. For a tip $x$ let $m_x$ be the number of the above charges before removing duplicate demands for the same spoke. Let $u_x$ be the number of the $2d_x$ chosen page edges at $x$ lying in centers. No edge counted by $u_x$ lies in a leaf, since shared edges were paid in advance. In particular $m_x+u_x\le 2d_x$, because different charges at $x$ concern different shared edges and each leaf has only one. At most $\lfloor u_x/3\rfloor$ further charges occur in the final center argument, and none if $d_x\le2$, since a center contains at most one endpoint of any base. A sufficient budget is therefore

$$
\sum_x\left(m_x+\mathbf 1_{d_x\ge3}\left\lfloor\frac{u_x}3\right\rfloor\right)\le B + \sum_x(d_x-1)
$$

where $B$ counts the duplicate leaf payments and the sums run over retained tips. One may also count any other unused initial payments once. For instance the right side increases by one for a tip with no $v$-spoke. This criterion allows shared edges with just one leaf and unpaid active endpoints.

### Further refinement when the other page is remote

The above charge on $cx$ may also be omitted if the chosen page of the base containing $c$ has no edge $cy$ in any unit through $cx$, where $y$ is that base's chosen tip. In the last two uses in the list, whenever the charge is needed, $cy$ is present in a unit through $cx$. It remains to justify the omission for a leaf $F$ with assignments $ac,ax$ and $a$ private, so its shared edge is $cx$.

In the direct two-page exchange without any unit seeing both pages, a neighbor of $F$ through $cx$ cannot contain $d$ since it contains $c$. Its only possible assignments are $bx,cy$, and it cannot see both. It can therefore avoid its assignment and $cx$ together. No other leaf needs the use of its shared edge.

In the two-disjoint-cross exchange a neighbor through $cx$ can only see $bx$, since $d$ is again excluded. It can avoid this edge and $cx$. If the neighbor is a center $Q$, one other leaf $L$ at $Q$ might require the use of another shared edge $e$ because it contains $bd$. When $Q$ has no assignment it can keep its initial packing. If $Q$ has the assignment $bx$, the vertex $b$ belongs to $e$ since it is common to $Q,L$. The other endpoint of $e$ is neither $c$ (because of $d$ in $L$) nor $x$ (because $bx$ is unbought). Thus $cx$ and $e$ are disjoint unused edges in $Q$. This cannot happen in a four-clique. In a five-clique $cx,bx,e$ form a three-edge path on four vertices. Complete that path to a four-cycle and use its complement in the five-clique, which consists of two edge-disjoint triangles. This avoids both shared edges and the assignment. There is no unresolved conflict.

Consequently the additional charges are needed only for pairs of chosen pages interacting in a single unit at the shared edge, or in the two units meeting there. Equivalently, one can skip all preliminary charges on shared edges and in the final cover pay one spoke for each distinct unpaid endpoint forced by the two identified types of obstruction at such edges. The same budget test applies with this smaller demand.

### Counting center savings last

The obstruction analysis does not require the running list of cover purchases to stay within budget at every intermediate step. For the sufficient test above one can therefore count additional savings from the final center covers. Having made the endpoint purchases, list the remaining crosses in each center. After the last overload step a minimum center cover containing them exists. Enumerate the three four-clique splits or ten five-clique splits, retaining those that cover the required crosses. Among these choose one with the largest number of edges already paid before the center covers. Centers are pairwise edge-disjoint, so their savings add exactly. This provides another sufficient test when the number of leaves paying each shared edge is small.

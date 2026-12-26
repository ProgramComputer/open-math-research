# A universal two-demand bound at competing preferred spokes

25 December 2026. [Uniform cover and proof guide](uniform-guide.md) · [Independent agent-assisted review](two-units-review.md). No Lean or Rocq verification.

This strengthens [the bounded-degree exchange](eight.md) for ordinary pair demands. The [orientation argument](oriented.md) sharpens the conclusion for a directed pair of spokes.

**Theorem.** For a fixed maximum packing and family of chosen type 3 owners, suppose a face receives two distinct preferred spokes of uniform owners. Every uniform owner preferring either spoke has at most **two** ordinary pair demands. This allows repetitions at all spokes and arbitrary four- and five-clique units.

This suffices for $\tau(G)\le2k+m$ if every chosen owner has at least three pair demands. By the second pair exchange every such owner is uniform, and the degree bound removes all competition between preferred spokes. Use [the opposite-pair cover](heavy.md#opposite-pair-cover). This consequence does not require two marks per owner.

Use Sections 1–2 of [the four-clique exchange](three.md) and the two alternative changes at a five-clique in [the arbitrary-unit version](eight.md#1-the-same-exchange-with-flexible-units). We recall the notation and give the new counting argument. The two-demand bound comes from varying the page at $T$. The only configuration needing another switch would place two disjoint conflicts in one five-clique. We resolve it by changing the page at $Z$.

## 1. Setup

As in the [initial exchange](three.md#1-the-exchange), $r,k$ denote vertices in this proof. Adjacency means adjacency in $R$. The owners $X=sax,T=rby$ have tips $t,u$, with preferred positions $sa,rb$ and distinct preferred spokes $xt,yu$ in $U$. The opposite labels there are $p\ell,pn$, with $p$ the fourth vertex. Fix one demand $rbe$ at $T$, with partner $Z=reg$ of tip $k$. The unit $W$ packs $gk$ opposite $pn$. A demand at $X$ takes the form $ijd$ with $\lbrace i,j \rbrace=\lbrace s,a \rbrace$ and partner $Y=idf$ of tip $v$, and a unit $V$ packs $fv$ opposite $p\ell$.

Consider the same exchange as before. Replace $X,T,Y,Z$ and the packed face of $U$ by

$$
ijd,\quad \alpha xt,\quad ifv,\quad rbe,\quad \gamma yu,\quad \beta gk,
$$

where $\alpha\in\lbrace i,j \rbrace$, $\gamma\in\lbrace r,b \rbrace$ and $\beta\in\lbrace r,e \rbrace$. Let $E,N_\gamma,B_\beta,A_\alpha$ denote the units packing $be,\gamma u,\beta k,\alpha t$, respectively. If the indicated edge is unused, the corresponding packing unit is absent. The edge must still remain available for the exchange. Call the edge we want to free together with the replacement packing, if any, a **source**. A source consumes the prescribed edge and the edges in that replacement packing. For a packed edge in a four-clique the **mandatory edge** is its opposite edge. Both possible replacement triangles must use that edge. The variable requests are $jd$ and $iv$ over all demands at $X$. They are distinct edges $wz$ rooted at $w\in\lbrace s,a \rbrace$ by the [earlier argument](three.md#1-the-exchange). A request unit is a previously unchanged unit packing some $wz$.

We use the following facts from the earlier exchanges.

1. The two request units of a single demand are separated by $X$. They are separated from $V$ by $Y$ and share no edge with $W$. They miss $t$ since $zt$ is absent. The units $V,W$ can absorb their respective possible shared-edge duties at $N_\gamma,A_\alpha$, freeing $fv,gk$. For $\gamma=b$ only $U$ through $u$ can share an edge with $W$. A shared edge at $V$ is possible only at $u=\ell$ and then $V$ can omit its endpoint other than $u$.
2. The units $E,B_r$ are disjoint since they contain $e,r$ of $Z$ but $E$ misses $k$. Likewise $E,N_r$ are disjoint (two different common tips would be required), as are $N_b,B_r$ (use $T$ and absence of $u$ from $B_r$). A shared edge of $N_\gamma$ with $B_r$ or $E$ must therefore be at $\gamma$. For the later choice $\beta=e$, $B_e,N_r$ are disjoint by $Z$ and $u,k$ nonadjacent. Nor can $B_e,N_b$ share an edge. Otherwise the adjacent $b,e$ lie in their private parts since $bk,eu$ are absent.
3. Apart from the deliberately shared terminals, the new vertices $d,v$ of each partner are distinct from $r,b,k$. The possible equality $d=e$ does not cause a repeated edge. For any fixed root $w$, the vertices $v$ such that $wv$ is the partner request are pairwise nonadjacent, since the units $V$ are distinct and share $p\ell$.
4. Neither $B_r$ nor $B_e$ can contain a vertex $v$. Indeed they miss $p$. If one contained $vk$, the residual triangle $vkp$ would have edges in that unit, $V$ and $W$, each missing the third vertex. Each edge must therefore be unused, since a packed edge belongs to its unique unit and every residual triangle lies in a unit. This contradicts maximality. See also [the same argument for unequal tips](single.md#the-residual-triangle-at-the-two-partner-tips).

A conflict in a request unit is an originally unused edge consumed by a source. It is remote when it misses the root, and a root conflict otherwise. A single conflict can cause a failure only in a four-clique, where it must be the edge opposite $wz$. Two different requests opposite a single edge are impossible among all request units because that edge and a root determine a triangle, and the two roots have separated units.

An outside source not containing either root can contact at most one request unit per root, by the outside vertex observation. Two contacts at different roots must be disjoint since otherwise the request units meet at $t$, impossible. For an outside source with no additional avoidance requirement we may arrange at most one conflict in total. Only a matching change at a five-clique could consume two disjoint previously unused edges. If it would make two contacts, the alternative matching avoids both. A source consisting only of an unused prescribed edge can make at most one remote contact.

## 2. Different tips

Let $t\ne u$. Initially take $\beta=r$. Neither root is adjacent to either $b,r$ by [the different-tip argument](three.md#1-the-exchange). Also no root is adjacent to $u$ by the owner edges when $u=x$, and otherwise by uniqueness on $ix,jx$. The edge $du$ is absent. For $u=x$, a residual $dx$ would give a pair demand at a nonpreferred position of $X$. For $u=\ell$ use uniqueness on $df$.

Choose $\alpha$ so $A_\alpha$ has no shared edge with $E$. If $A_\alpha$ meets $B_r$ in an edge it is at $k$, and $B_r$ avoids this edge. For either choice of $\gamma$ let $N_\gamma$ avoid a shared edge with $E$ or $B_r$ at $\gamma$ if present. The units $A_\alpha,N_\gamma$ cannot share an edge because $tu$ is packed in $U$. The only potential conflict of $A_\alpha$ with the request units of the attempted demand is through $\alpha$. Have $A_\alpha$ avoid this single conflict, if required, varying its replacement when we change the demand under consideration. This does not affect $E,B_r,N_\gamma$.

The three sources $E,B_r,N_\gamma$ have no roots, hence cannot directly block a request. Each has at most one remote conflict. Indeed the matching change at a five-clique consumes an edge at $b$ or $r$, not in any request unit. This remains true with an avoidance. Fix the changes at $E,B_r$ independently of $\gamma$.

Call these two sources the base. A request that can be freed in the presence of the base might still be blocked by a conflict from $N_\gamma$. However no one request unit can receive such a conflict from both choices of $\gamma$. Both source units contain $u$ outside the request unit, and the outside vertex observation applies. An unused $\gamma u$ cannot belong to a request unit.

First suppose the base contacts distinct request units, or has at most one conflict. [Section 4](#4-a-common-contact-unit) handles two conflicts in one request unit.

* Each four-clique receiving a base conflict accounts for at most one failure before considering $N_\gamma$. A five-clique receiving a single base conflict accounts for none.
* For a demand with both requests individually feasible against the base to fail for both choices of $\gamma$, each of the two request units must fail with one of these choices. In particular the unit packing $iv$ must fail. A conflict from $N_\gamma$ alone can never block $iv$. If $u=x$ use separation by $X$. Otherwise $u=\ell$ is adjacent to $v$, so a shared edge with this unit must contain $v$ by private-parts separation. A four-clique packing $iv$ can avoid this and any nonblocking base conflict by omitting $v$, since all conflicts miss $i$. Thus the unit at $iv$ must be a five-clique receiving a base conflict. It can serve as such a witness for only one demand, since the possible $v$ at a given root are pairwise nonadjacent.

Charging each failure as described gives at most two in all. An already unused variable edge cannot be touched by the outside sources, so does not require a unit.

## 3. Equal tips

Let $t=u$. Initially take $\gamma=\beta=r$. Choose $\alpha$ to avoid $E$ as before. Consolidate the changes for $A_\alpha,N_r$ when one unit packs one required edge and contains the other. Otherwise $A_\alpha$ misses $r$, and $B_r$ misses $t$, so these two units cannot share an edge by private-parts separation and the residual edge $tr$. Have $B_r$ avoid any shared edge with $N_r$ at $r$. This permits the usual changes at $A_\alpha,N_r$ including consolidation.

Neither $A_\alpha$ nor $N_r$ can consume a request since $zt$ is absent. Nor can a unit through $t$ give a remote conflict. If it misses the root, $wt$ joins the two private parts, impossible. If it contains the root, shared edges are incident with the root.

No request unit receives two root conflicts. At the root of a separate $A_\alpha$, the choice of $\alpha$ excludes even membership of the root in $E$. Indeed a residual $\alpha b$ would put $\alpha bt$ in $A_\alpha$ by its packed edge $\alpha t$ and hence give an edge shared with $E$ if $\alpha\in E$. Consolidation excludes $N_r$ there, and membership in $B_r$ would likewise force $\alpha rt$ into $A_\alpha$. The unit $E$ is disjoint from both $N_r,B_r$. If $N_r,B_r$ contain the same root $w$, they share $rw$. A third unit through $w$ cannot share two distinct edges with them. If it contains $rw$, a second shared edge gives three common vertices with one of the units. Otherwise the two nonroot endpoints would be adjacent private vertices. This is [the reviewer's argument](eight-review.md#optional-strengthening-for-separate-review).

We can bound the cost of a source containing a root more closely. Such a source among $E,B_r$ can directly consume at most one request under the following choices.

* In a four-clique omit $e$ at $E$ or $r$ at $B_r$. This leaves $b$ or $k$, which is not a request endpoint, and at most one other edge at the root.
* If $B_r$ is a five-clique with root $w$, then $wr$ is unused because $wrt$ is a triangle in $R$ and $t$ is outside $B_r$. Avoid $wr$ in the two-edge change, which also handles any $N_r$ overlap. The vertex $w$ remains off center, and one of its two used edges is $wk$. Indeed if $k$ is the old center, $w$ stays in the old matched pair away from $r$, with the other vertex of that pair becoming center. If $rk$ is a noncentral pair, the new matching pairs $w$ with $k$.
* For a five-clique $E$ with root $w$, take a packing avoiding $be$ in which $w$ has degree two and uses $wb$. This is always possible. Choose a center outside $w,b,e$, and on the other four vertices use the matching containing $wb$. The unit $E$ has no avoidance requirement beyond $be$.

For an outside $E$ choose an unrestricted change giving at most one conflict. For an outside $B_r$ we also arrange at most one conflict. We first treat the case where $rk$ is packed. The case of an unused $rk$ is treated separately below.

**Avoiding a contact at a root in $N_r$.** If $N_r$ contains a root $w$, then avoid a contact of $B_r$ with any request unit through $w$. Without an $N_r,B_r$ shared edge this is possible by the outside vertex observation and the two alternative changes in a five-clique. A four-clique $B_r$ could be forced to use only its mandatory edge, but this edge cannot be shared with a unit through $w$, since $wr$ is present and $r$ is private to $B_r$. If $N_r,B_r$ do share an edge $rh$, the required avoidance at $rh$ already suffices. Indeed $w$ is private to $N_r$, so its only neighbors in $B_r$ are $r,h$. The other root is nonadjacent to $r$ by uniqueness on $sa$. Thus this precaution leaves only the other root for an actual conflict. When $N_r$ contains no root but $B_r$ must avoid an edge shared with it, no root is adjacent to $r$ by the triangle with the packed edge $rt$. A matching change in $B_r$ uses an edge at $r$ which cannot give a conflict. In the remaining unrestricted case use the choice in Section 1.

**An unused $rk$.** An unused prescribed edge $rk$ can occur in at most one request unit. Suppose such a unit $H$ has root $w$ in $N_r$. Now $H$ misses $t$, so the two units are distinct and their common edge $wr$ was unused. The edges $wr,rk$ are both unused and meet at $r$. In a four-clique $r$ is the fourth vertex. In a five-clique $w,k$ are the two unused neighbors of $r$, so they form one of the original noncentral packed pairs. In either case exactly two packed edges in $H$ meet $w$. One is $wk$, which cannot be a request. Hence at most one request can fail in $H$, even if $N_r$ consumes $wr$. This uses the [unused-edge repair](two-units-review.md#required-repair-in-section-3).

**Counting the remaining losses.** A root conflict from a separate $A_\alpha$ can be avoided altogether in the attempted demand's request unit at that root. The unit $N_r$ handles any shared edge at $t$ with $A_\alpha$. The interaction at $W$ is handled by $W$ as usual.

Apart from the unused $rk$ case just counted, a root conflict and a remote conflict in one request unit must be disjoint. Indeed $E,B_r$ are disjoint, $E,N_r$ are disjoint, and a remote conflict from $B_r$ at a root in $N_r$ was excluded above. The same disjointness applies to an unused $be$, since both $N_r$ and $B_r$ miss $b,e$. Disjoint conflicts require a five-clique, since unused edges of a four-clique form a star. In this five-clique the root is off center. The two disjoint conflicts form a matching of the unused four-cycle. By switching to the other matching around the original center, we can free the packed noncentral edge at the root. Thus at most the packed edge to the center can fail. In particular whenever there is at most one remote conflict per request unit, we lose at most one request per outside source in addition to at most one direct loss per rooted source. Thus, except when both remote conflicts occur in the same request unit, there are at most two failures.

## 4. A common contact unit

The only remaining case for either comparison of tips has $E,B_r$ outside the roots, both forcing conflicts in one request unit $K$. To be precise, we first deal with the possibility that we can change the choice at either source.

If $E$ is a five-clique, choose its change avoiding this contact. This is unrestricted. Since the other choice had a contact with $K$, at most one other contact can occur in the new choice by the outside vertex observation, and it cannot again be with $K$. A four-clique $E$ can likewise avoid the conflict unless its mandatory edge is involved. In either case with an avoidance we return to the bounds above. Thus for present $E$ suppose the contact is mandatory in a four-clique. If $E$ is absent its one edge $be$ supplies this conflict.

The choice of $\alpha$ is now free with respect to $E$. In the four-clique case, any other contact at the same root as $K$ is excluded by the outside vertex observation, and one at the opposite root would force the common fourth vertex to be $t$, absent from $E$. The unit $A_\alpha$ itself is not $K$ since it contains $t$. An absent $E$ also imposes no constraint.

For unequal tips take $\alpha$ avoiding a shared edge of $A_\alpha$ with $B_r$ by the outside vertex observation at $t$. This removes the only possible constraint on the change in $B_r$. For equal tips $B_r$ was already unrestricted unless we imposed an avoidance with $N_r$, or a precaution at its root. A common contact forces $K$ to be a five-clique centered at its root, since the two remote conflicts are disjoint. If $N_r$ contains a root $w'$, then $w'$ cannot be the root of $K$. For a present $B_r$ use the precaution in Section 3. For an unused $rk$, the repair there would place $wr$ among the unused edges of $K$ at its center $w$, impossible.

We justify that the change at $B_r$ can also be made unrestricted in the equal-tip case whenever this is needed to avoid $K$.

If $rt$ was unused, choose $\alpha$ nonadjacent to $r$. Such a choice exists by tip uniqueness on $sa$. No packing unit $N_r$ is then needed. In the remaining paragraphs assume $rt$ packed. We distinguish a shared edge from a shared vertex. In the latter case we permit a new contact at $w'$ and prevent an intersecting root conflict separately.

**A shared edge.** If $B_r,N_r$ share $rh$, arrange that $N_r$ avoids $rh$ instead. Choose $\alpha$ nonadjacent to $h$. There is such a choice by tip uniqueness. Then $\alpha$ is also nonadjacent to $r$, since any root adjacent to $r$ lies in $N_r$ by the triangle with $t$ and hence is adjacent to $h$ (a root cannot equal $h$ since $B_r$ is outside). We avoid consolidation. Assign any shared edge of $A_\alpha,N_r$ to $A_\alpha$. In fact $A_\alpha,B_r$ have no common vertex. A common vertex would form a triangle with $r,t$ and therefore lie in $N_r$, so it could only be $h$. This is excluded by the choice of $\alpha$. Any resulting root conflict from $A_\alpha$ is disjoint from the new remote contact of $B_r$. The original contact at $K$ from $E$ has no root conflict, as the root there is the center. If $N_r$ has a root $w'$, no request unit there can share an edge with $B_r$ because $w'$ has only $r,h$ as neighbors there. Such a unit would contain the triangle $w'rh$ already in $N_r$. Thus a new contact away from $K$ causes at most one loss as in Section 3.

**A shared vertex.** There remains a precaution at $w'$ when $N_r,B_r$ meet only at $r$. Here choose $\alpha$ nonadjacent to $r$, leaving no separate $A_\alpha$ at $w'$. A new contact at $w'$ may intersect a root conflict from $N_r$ only at $r$. We may choose $N_r$ to avoid $w'r$ together with its required $rt$. The unit $A_\alpha$ is separated from $N_r$ since its root is the other root. This preserves the earlier disjointness analysis.

Thus $B_r$ too can avoid its conflict with $K$ if it is a five-clique, or a four-clique without a mandatory contact there. Making the change leaves at most one different contact, since there are at most two potential contacts, one per root. In every case where the common contact is eliminated, the earlier count gives the desired bound.

The remaining case has both conflicts mandatory, allowing for a prescribed edge that was unused. In fact neither can be an unused prescribed edge. If both are, $K$ contains the owner edge $br$. If just $be$ is, then $b$ in $K$ and $r$ in $B_r$ are private vertices across a shared edge, giving two common residual neighbors on $br$. Interchange the two sources for the other case. Consequently $E$ and $B_r$ are four-cliques, each with its mandatory edge in $K$. The root of $K$ is its five-clique center $w$.

For unequal tips choose $\gamma$ so $N_\gamma$ has no contact with $K$, as in Section 2. For equal tips keep $\gamma=r$. If we do not yet switch away from $B_r$, any failed demand must now have a request in $K$. For unequal tips the only other possible obstruction is $N_\gamma$, and on a demand avoiding $K$ we may choose $\gamma$ separately so that this sole source does not oppose its connector request. It cannot block the other request on its own. For equal tips the remaining sources only have root conflicts, which suffice for no failure on their own by Section 3.

## 5. Switching the partner page

Among requests in $K$ there is at most one of the form $iv$, since all have the same root and the possible $v$ there are pairwise nonadjacent. Consider all the other demands having request $jd$ in $K$. They all use $j=w$ and the same other root $i$. We show at most one of them can fail.

Switch to $\beta=e$. Since $k$ is outside $K$, only $B_r$ through $k$ can share an edge with $K$. Thus $B_e$ does not, and an unused $ek$ cannot belong to $K$. Have $E$ omit $e$, giving no interference with $B_e$. Its mandatory edge remains the only conflict in $K$ and does not preclude freeing any single edge of a five-clique. Use $\gamma$ as just specified to exclude contact with $K$ for unequal tips. If $\gamma=b$ let $N_b$ avoid any overlap with $E$ at $b$. The unit $B_e$ shares no edge with either $N_\gamma$ by Section 1.

Choose $\alpha$ avoiding a shared edge of $A_\alpha$ with $B_e$. This is possible since $t$ lies outside $B_e$. For equal tips use absence of $tk$. For unequal tips and $t=y$ again $tk$ is absent. For $t=n$ the edge $et$ is absent by uniqueness on $eg$. In particular a prescribed unused $ek$ cannot lie in $A_\alpha$. If $B_e$ contains a root, choose the other root for $\alpha$, ensuring separation at $X$. This choice of $\alpha$ causes no interaction with $E$ by Section 4. For equal tips consolidate or arrange $A_\alpha,N_r$ as usual. For different tips $A_\alpha$ may again avoid one possible root conflict in the attempted exchange.

Now only the requests $iv$ at the opposite root need attention. Their packing units, when present, are all distinct by nonadjacency of the $v$. The unit $E$ has no contacts at this root, since it shares its mandatory edge with $K$. No source directly consumes $iv$. For $B_e$ this follows from Section 1, fact 4, and the other sources miss either $i$ or $v$. An unused $iv$ is therefore safe.

If $B_e$ does not contain $i$, it affects at most one request unit through $i$ by the outside vertex observation. This includes an unused $ek$ in place of $B_e$. At every other request unit the only remaining source for unequal tips is $N_\gamma$, which cannot block $iv$ alone. For equal tips the remaining root conflicts of $A_\alpha,N_r$ cannot both occur at the same request unit, by consolidation. Thus at most one request fails.

If $B_e$ contains $i$, it gives only root conflicts. The unit $A_\alpha$ is separated by the choice of the opposite root. For equal tips $N_r$ does not contain $i$ by separation from $B_e$ through $Z$ and cannot supply a remote conflict. For unequal tips $N_\gamma$ can meet only one request unit through $i$. A root conflict alone never causes failure. Again at most one demand fails.

Counting the possible one request $iv$ in $K$ and the one remaining failure establishes the degree bound of two.

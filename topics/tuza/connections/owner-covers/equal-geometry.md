# Competing distinguished slots with the same tip

Partial result toward Tuza #343, 26 December 2026 UTC. No formal verification. Use the [direct exchange](direct.md), [contact lemmas](virtual-structure.md), [initial exchange](three.md), [local repackings](eight.md), [two-demand proof](two-units.md) and [its review](two-units-review.md).

**Proposition.** Suppose $X$ is uniform, and its distinguished spoke and a distinct distinguished spoke lie in one packed face. If the comparison owner uses the **same tip** as $X$, the enlarged degree of $X$ is at most three. The comparison owner need not be uniform. Repeated spokes and virtual connectors are allowed.

## 1. The common exchange

In the earlier notation $X=sax,T=rby$ have tip $t=u$. The unit $U$ packs $xyt$ with fourth vertex $p$. Fix any one comparison demand $rbe$ with partner $Z=reg$ of tip $k$. Vary the demand $ijd$ of $X$ where $i,j$ in either order are the two roots $s,a$, and its partner is $Y=idf$ of tip $v$. Units $W,V$ pack $gk,fv$ opposite $xp,yp$ respectively. Write $D'=beh$ with tip $l$ when $be$ is virtual, and $D=jdw$ with tip $z$ when $jd$ is virtual. All adjacencies below are in $R$.

Replace the four owners and the packed face in $U$ by

$$
ijd,\quad \alpha xt,\quad ifv,\quad rbe,\quad \gamma yt,\quad rgk .
$$

Here $\alpha$ is a root and $\gamma\in\lbrace b,r\rbrace$. The final page can change to $egk$ in Section 4. As in the initial exchange, free $fv,gk$ in $V,W$. For each of $\alpha t,\gamma t,rk$ use its unit $A_\alpha,N_\gamma,B$ respectively when packed. Also use $E$ for $be$ when ordinary and packed. For an initially unused prescribed edge, its source consists of just that edge. When $be$ is virtual call the two residual edges of the replacement page of $D'$ the source $E$. We usually take the two unused spokes, $hl$ and one of $bl,el$.

Call $iv$ and, when ordinary, $jd$ the genuine requests. The distinctness of the partner units and of all genuine requests follows from the [slot geometry](virtual-structure.md#objective). In particular every $v$ is distinct and these vertices are pairwise nonadjacent. No such request unit contains $t$. For a virtual $jd$, replace $D$ by its page using just unused spokes, namely $jwz$ if $jz$ is unused and $dwz$ otherwise. Thus $wz$, and also $dz$ when unused and selected, are protected contacts in Lemmas 4–5 of [the contact proof](virtual-structure.md). We call these **protections**, keeping an initially unused $jz$ separate. A protection cannot be in a unit through either root. It can serve two demands only for a single $D=jd_1d_2$ with both $jd_1,jd_2$ virtual. Then $jz$ is packed.

Here are useful separations specific to equal tips.

* Neither root sees $k$ or $g$, by uniqueness on its owner edge to $x$, since $xk,xg$ are residual. Thus $B$, and also $B_e$ on switching to $ek$, are always outside both roots. Similarly $b,r$ miss every $v$, by uniqueness on their owner edges to $y$. The edges between the root pair $s,a$ and comparison pair $r,b$ form a matching by uniqueness. The terminals $d,e$ are outside the opposite root pair by [the donor geometry](donor-geometry.md#1-roles-and-geometry).
* For a virtual comparison $h$ misses $t$, so cannot be a root. Also $h$ misses $y,r,k$, and $l$ misses $r$ by the contact proof. Lemma 1 there does not need uniformity. In particular a residual $hy$ would make $hby$ an ordinary pair at $D',T$. The opposite spokes $el,rt$ would be packed opposite a common label, giving two common neighbors on the owner edge $er$. Thus $E$ can contain a root only as $l$. We cannot have $D=D'$ since $D'$ misses both roots.
* The sources $E,B$ are vertex-disjoint, as are $E,N_r$ and $B,N_b$. For genuine units use the initial exchange. For virtual $E$ all of $b,e,h,l$ miss $r$. All of $e,h$ miss $t$, so the only possible interaction with any unit through $t$ is at $bl$. For genuine $E$ a shared edge with a unit through $t$ must contain $b$, by $bt$ and private-parts separation. Likewise for $B$ such a shared edge must contain $r$.
* The usual separations from $V,W$ still hold. In particular $w,d$ miss $x,t$ and $z$ is outside $V$, so protections cannot occur at $V,W$ or any source through $t$. For $E$ virtual, $h,e$ miss $y$ (for $e$, a residual $ey$ gives a second demand at $T$ via $rye$), $b$ is outside $V,W$, and $l$ is outside $W$ by the contact lemma. An initially unused $jz$ is outside $V,W$ since $j$ is outside both. For an individual demand its partner request at $i$ is separated from all units at $j$.

We use [the usual local changes](eight.md#1-the-same-exchange-with-flexible-units). In an outside genuine unit freeing one packed edge, the two choices in a four-clique consume two unused edges each, with only the opposite edge mandatory. In a five-clique the choices consume complementary pairs of unused edges. Either both pairs consist of two incident edges, or each is a matching with an edge at each prescribed endpoint. A source through $t$ cannot consume a genuine request. It can share an edge with a genuine request unit only at that unit's root, since otherwise the residual edge from the root to $t$ would join private parts. An unused prescribed edge through $t$ is harmless.

An outside source has at most one potential contact per root with genuine request units or protections. Contacts at opposite roots are disjoint. Thus for unrestricted changes select at most one such contact, using the other matching if necessary. An initially unused prescription can count only once. For a virtual comparison with $l$ outside both roots use Lemma 6 of the contact proof.

One genuine remote conflict, meaning an initially unused edge of the request unit away from the root consumed by a source, can alone lose at most one request. The sole possibility is opposition in a four-clique. With one additional root conflict disjoint from the remote conflict we can still lose at most one request. This case requires a five-clique and the other matching frees the noncentral packed pair, as in [the equal-tip count](two-units.md#3-equal-tips). The possibly lost request is always the one to the center, even if the root conflict varies from attempt to attempt.

## 2. A comparison source $E$ containing a root

Write $J$ for that root, $I$ for the other. Take $\gamma=b$ and $\alpha=I$. If $E$ is genuine, $Jb$ is unused because $Jbt$ lies outside $E$. Choose a replacement freeing $be$ with degree two at $J$ and using $Jb$. In a four-clique omit $e$. In a five-clique take a center outside $J,b,e$ and the matching using $Jb$. A bare $be$ cannot be rooted.

If $E$ is virtual, we have $l=J$. Use $Jbh$ for $D'$, whether or not $Jb$ was packed. In both cases $E$ uses just $Jb$ and one further edge at $J$. Only the latter can directly consume a genuine request, so there is at most **one** direct loss.

If either $bt$ or $Jb$ is packed, use the unit containing the triangle $Jbt$ to free both. Call this unit $N$. It can use $Jt$ and just one more edge at $J$ after the change. Omit $b$ in a four-clique. In a five-clique take a center outside $J,b,t$ and the matching using $Jt$. If both prescribed edges were unused no change is needed there.

No genuine request unit receives two different root conflicts from $E,N$. For genuine $E$ the two units share $Jb$, so a third unit through $J$ meeting each in distinct edges would contain a triangle already in one of them or join private parts. For virtual $E$ the same argument applies to $Jb$. A conflict at $Jh$ together with one at $Jq$ in $N$, $q\ne b$, would give another common neighbor $q$ on $bh$ in $D'$. All conflicts with $B$ are disjoint from these root conflicts. A separate $A_I$ can avoid its one attempted root conflict or the unused $Iz$ needed in a virtual demand at $I$. Assign any overlap of $A_I,B$ to $B$ to avoid. Such an overlap is $ra$ for some $a$, and then $I$ sees only $r,a$ in $B$, already giving the contact with $A_I$. In particular there is no genuine request contact or protection for $I$ in $B$.

### Switching a repeated unused spoke

Consider a virtual demand with $j=J$ for which $Jz$ was unused but is consumed by $E$ or $N$. Use $dwz$ instead, freeing the packed $dz$ in its unit $H$. This unit is separated from all units at $J$ by $D$ and from all units at $I$ by $Y$. It is separated from $V$ by $Y$, and misses $x,p$ because $d$ does, so it shares no edge with $W$. It misses $w$ by $dw$. In the case of virtual $E$ its edges at $J$ cannot interfere either. The only possible obstruction to freeing $dz$ is therefore from $B$.

The possible $z$ lie in a list of length at most three, $b$, one endpoint from $E$, and one from $N$. All miss $r$. For the extra endpoint of a virtual $E$ this uses $hr$ absent. Otherwise use $br$ an owner edge with tip $t$, noting $z\ne t$. Hence $B$ misses $z$, and $H$ misses $r$. For $z=b$ any edge shared with $B$ gives two common neighbors of $b,r$, impossible. For each other $z$, at most one such $H$ can share an edge with $B$, by the outside vertex observation at $z$. Different demands with that same $z$ have different units $H$, since an edge between the two $d$ would give an equal-tip pair of distinct one-mark owners at $J$. Thus at most **two** demands can suffer this switch obstruction, even with arbitrarily many repeated $Jz$.

### Choosing the change at $B$

We must keep those two potential losses separate from the usual charges. Call an edge of $B$ a switch obstruction if it opposes $dz$ in one of these four-cliques $H$. Only these edges can block a switch. Each misses $r$. Neither endpoint sees either root. Indeed the sole neighbor of $J$ in $H$ is $z$ by $Jd$ in $D$, while the only possible neighbor of $I$ is $v$ by $Id$ in $Y$. Neither $z$ nor $v$ belongs to $B$.

A switch obstruction is disjoint from any ordinary contact in $B$ and from every protection there. For ordinary contacts both endpoints see their root. For a protection suppose one endpoint $a$ of the obstruction is the vertex on an owner edge from the protection's root, the other endpoint of the protection being its tip. At root $J$, $a$ sees $z$ in $H$, forcing that tip to be $z$, absent from $B$. At root $I$, the triangle $Iad$ is an ordinary pair since $ad$ belongs to $H$ and $a\ne d$. Its one-mark position $Ia$ must be marked. Its opposite spoke must then join the connector's third terminal to its tip and be packed opposite $yp$, impossible since such a terminal misses $p$. Here the one-mark owner is distinct from the core $Y$.

Thus if the two new unused edges at $B$ meet, the change can cause only switch obstructions or only one ordinary contact or protection. For a matching change there is an edge at $r$. It cannot be a switch obstruction or a contact at $J$, since $J$ misses $r$ and $r$ sees $t$ (so cannot be an auxiliary vertex or third terminal). Choose the matching avoiding the at most one contact through $r$ at $I$. This also works with the avoidance at $ra$ above, since in that case no contact at $I$ is possible. A bare $rk$ misses all switch obstructions. In all cases $B$ costs at most **two**, either for the switched demands or for one physical contact, including a possible double protection. Together with the one direct loss this proves the proposition for rooted $E$.

## 3. Both comparison sources outside the roots

Keep $\gamma=r$. We count contacts at **all** genuine units through either root, together with the protections from Section 1. This includes units used only in a later switch. Fix the choices at $B,E$ for the initial attempts at every demand. Each source will consume at most one physical contact. In one case $E$ can instead interfere with a page switch. We show that this costs at most one demand.

### Neither root sees $r$

Choose $\alpha$ so $A_\alpha$ has no overlap with $E$. For genuine $E$ use the outside vertex observation at $t$, and for virtual $E$ choose a root missing $b$. The unit $N_r$, if present, contains no root. Have it avoid any shared edge at $t$ with $A_\alpha$. The residual edge $rt$ rules out a shared edge of $A_\alpha,B$ by private-parts separation. Have $B$ avoid any overlap with $N_r$ at $r$. In a matching change at $B$ the edge at $r$ cannot be a contact. Neither root sees $r$, and $r$ sees $t$, so it cannot be an auxiliary vertex or third terminal. The other changes at $B,E$ have the usual allowance of one contact each.

For each demand a separate $A_\alpha$ can avoid its one possible shared edge at the request unit through $\alpha$. If $j=\alpha$ and $jd$ is virtual, it can instead avoid an initially unused $jz$ required for the page. The avoidance is compatible with freeing $\alpha t$ because the two edges meet at $\alpha$.

### A root $J$ sees $r$

Write $I$ for the other root and take $\alpha=J$. We cannot simply assume that a unit packing $rt$ can avoid any desired edge at $J$. In a four-clique on $J,r,t,q$ packing $rt$, a change freeing $rt$ must use $Jq$. We therefore fix the change at this unit first and deal separately with any forced use of an unused spoke.

When either $Jt$ or $rt$ was packed, the residual triangle $Jrt$ lies in the unit $P$ packing that edge. Free both edges there. Omit $t$ in a four-clique. In a five-clique take a center $q$ outside $J,r,t$ and the matching containing $Jr$. Thus the new edges at $J$ in the replacement packing are $Jr,Jq$, where $q$ in a four-clique denotes its remaining vertex. Fix this choice for all demands. When both prescribed edges were unused, no unit needs changing here. There is no separate $A_I$. The source $E$ is disjoint from every unit through $r$.

Choose $B$ to avoid **every** contact at $J$, including any shared edge with $P$. Indeed if $B$ is a unit and shares $ra$ with $P$, then $J$ sees only $r,a$ in $B$. Their triangle with $J$ lies in $P$ and the only contact at $J$ is $ra$. A protection there would require a sole neighbor of $J$ in $B$. More generally, an edge shared by $B$ and a unit through $J$ must contain $r$, by $Jr$ and private-parts separation. In a protection at $J$ the tip would have to be $r$, again because $J$ would have only one neighbor in $B$. There is at most one contact at $J$, so we can avoid it together with $rk$ by the incident-pair rule. A bare $rk$ cannot be a contact at $J$. The vertex $k$ misses $J$ and sees $x,p$, so it is neither a protected auxiliary vertex nor a third terminal. This leaves at most one contact from $B$, at $I$.

At a genuine request unit through $J$, a possible root conflict from $P$ is disjoint from any remote conflict from $E$. The single root conflict cannot block a request by itself. With one remote conflict the last paragraph of Section 1 applies. It remains to consider a virtual connector $Jd$ whose required unused spoke $Jz$ is consumed by $P$.

### Switching a page at $J$

As in Section 2 use $dwz$ instead of $Jwz$, freeing the packed edge $dz$ in its unit $H$. All separations there from units through the roots and from $V,W$ hold. The protection $wz$ is still required and is counted as before. The only possible values of $z$ for these switches are $r,q$.

If $z=r$, then $E$ misses $H$. When $B,H$ differ, any shared edge contains $r$ and can be avoided in $H$ together with $dr$. The same holds for a bare $rk$. If $B=H$, free $rk,rd$ together by the incident-pair rule, changing the choice at $B$ for this attempt only. This gives no further conflict. The unit is separated from the partner request at $I$ by $Y$, misses $w$ by $dw$, and cannot share an edge with $P$ since its only neighbor of $J$ is $r$.

Now suppose $z=q\ne r$. We have $rz$ in $P$, while $rd$ is absent by uniqueness on $Jd$. In particular $r$ is outside $H$. An edge shared by the units $B,H$ must contain $z$, by $rz$ and private-parts separation. A bare $rk$ misses $H$. Thus $B$ alone cannot block this change. We charge a switch to $E$ if $E$ consumes **any** edge of $H$, even when $B$ and $E$ together would still permit the change.

There is at most one such charge. The vertex $z$ lies outside $E$ since it is in $P$. Distinct demands with this same $z$ have different units $H$, as in Section 2. A genuine unit $E$ can share an edge with at most one such $H$ by the outside vertex observation at $z$. Moreover $b,e$ both miss $z$ by uniqueness on $br,er$ and $rz$, since $z\ne t$ and $z\ne k$ (only $z$ sees $J$). Here $z$ differs from $b,e$ since they miss $r$. Thus a bare $be$ cannot be charged, and for virtual $E$ only $hl$ could lie in $H$. That edge and $z$ determine at most one such unit.

An edge of $H$ consumed by $E$ is disjoint from every ordinary contact or protection in $E$. To see this, the only neighbor of $J$ in $H$ is $z$ and the only possible neighbor of $I$ there is $v$. Neither belongs to $E$. Indeed $b$ misses $v$, and for virtual $E$ also $h,e$ miss $y$ while $l$ sees $b$. Thus neither endpoint of the consumed edge sees either root. This rules out meeting an ordinary contact or the tip of a protection. To rule out meeting the other endpoint of a protection, use the argument of Section 2 at an endpoint $a$ of the consumed edge. At $J$, the edge $az$ forces the tip on $Ja$ to be $z$, outside $E$. At $I$, if $a=d$ then $Id$ already belongs to the core owner $Y$. Otherwise the ordinary pair $Iad$ would force a protected owner's third terminal to see $p$, as in Section 2.

Consequently a change at $E$ using two incident unused edges cannot incur both this charge and a contact. A matching change at $E$ uses one edge at each of $b,e$ and therefore cannot incur this charge at all. Choose the matching giving at most one contact as usual. These choices also cover virtual $E$, whose spent spokes meet at $l$.

### Counting

If the two sources do not make remote conflicts in the same genuine request unit, each source can lose at most one demand at a genuine unit or a switched page, or at most two for a protection. To lose four requires two double protections. We resolve this possibility next. If both contacts are in the same genuine unit, neither source incurs a switch charge and only demands with genuine requests there can fail. Section 4 handles this case.

### Two double protections

Suppose $B$ consumes $d_1z$ for $D=jd_1d_2$ with both $jd_1,jd_2$ virtual. We have renamed the indices if necessary. The source $E$ consumes a protection for another such owner. A bare $rk$ is impossible here by the exclusions on $r,k$. Keep these choices at the two sources.

Try the demand $ijd_1$ with the page $jd_2z$ of $D$, instead of its original replacement page. This avoids $d_1z$ and needs $d_2z,jz$. The first is still free since $B$ cannot contain $d_2$ and $E$ misses $z$. Write $K$ for the unit packing $jz$, and choose $\alpha=i$, still with $\gamma=r$. Neither source consumes an edge in any genuine unit through a root, including $K,A_i$ and the unit for $iv_1$. Indeed include all those units as possible contacts in Lemmas 4–6 of the contact proof. The physical contacts already used exclude all others. Thus if $N_r$ is through a root it too is safe from the base sources.

The key point is $rz$ in $B$ when $r\ne z$. If $r$ sees $j$, then $r=z$ by $rd_1$ and uniqueness on $jd_1$. In that case $jrt$ is a residual triangle with $jr$ packed, so $t\in K$. Free $jr,rt$ together there. This unit is separated from the changes at $i$.

Otherwise $N_r$, when present, misses $j$. It cannot share an edge with $K$ unless $t\in K$, by the residual edge $jt$. If $t\in K$, the shared edge must be $tz$ by $rz$ and private-parts separation, since $r$ is outside $K$. Free $jz$ while avoiding $tz$ there. A bare $rt$ is outside $K$.

To finish the choices through $t$, consolidate $A_i,N_r$ when either unit contains the other's prescribed edge. This unit through $i$ has no interaction with $K$ or the base. In the separate case have $N_r$ avoid any overlap at $r$ with $B$, and $A_i$ any overlap at $t$ with $N_r$. The partner request at $i$ gets at most one root conflict and no remote conflict. Neither $K$ nor a unit through $t$ can take $d_2z$, by the owner edge $jd_2$ and the absence of $td_2$. Also $K$ misses $x,p$ by its root, so cannot interfere with $W$, and $j$ misses $y,p$, excluding every edge of $V$ except its uniquely packed $fv$. These changes give the augmentation. Thus the two double protections cannot account for four failures.

## 4. Both remote conflicts in one genuine request unit

The two remote contacts are vertex-disjoint, so their four endpoints are the noncentral vertices of a five-clique $K$ centered at one root $J$. At most one request in $K$ is a partner request, since all $v$ are pairwise nonadjacent. All remaining failed demands have an ordinary connector $Jd$ in $K$ and a partner request $Iv$ at the other root. It suffices to show that at most **two** of these demands can fail. In particular the following switch need only work on ordinary connectors.

Neither $r$ nor $b$ lies in $K$. Otherwise the corresponding packed edge at $J$ forces the residual triangle with $t$ into $K$, which misses $t$. Neither source is a bare prescription. Also $e$ is outside $K$. Indeed $e$ is outside $B$ by $re$, and $k$ is outside $K$ since $J$ misses $k$, so the edge $ek$ rules out $e$ in $K$ by private-parts separation for $K,B$. In particular a virtual $E$ must have its conflict in $K$ at $hl$. Then $l$ is in $K$ and outside $B$ by the absence of $lr$, so $lk$ is absent as well.

Switch the comparison partner page to $egk$ and the corresponding source to $B_e$ through $ek$. Since $k$ lies outside $K$ and $B$ already shares an edge there, $B_e$ cannot do so by the outside vertex observation. The new source is outside the roots by the absence of root adjacencies to $k$. Choose $\alpha$ avoiding any shared edge of $A_\alpha$ with $B_e$ by the outside vertex observation at $t$, which misses $k$. Keep $\gamma=r$. The source $B_e$ has no overlap with $N_r$ by $Z$.

For genuine $E$, assign any overlap with $A_\alpha$ at $b$ to $E$ to avoid. Assign any overlap at $e$ of $B_e$ and $E$ to $B_e$. For virtual $E$ neither avoidance is needed. Its spent $hl$ in $K$ excludes contact at any other edge with $A_\alpha$ by Lemma 6. The edge $hl$ itself cannot also be in $A_\alpha$, by separation of units at opposite roots or uniqueness of the triangle on $J,h,l$ at the same root. Also $b$ misses $k$, and $l$ misses $k$ as just proved. Thus the spent spokes cannot be in $B_e$. Consolidate the duties of $A_\alpha,N_r$ as usual if needed, otherwise have $N_r$ avoid any shared edge at $t$.

Only the single possible contact from $E$ remains in $K$. A unit through $t$ cannot make a remote contact there and the center admits no root conflict. Thus any individual $Jd$ can be freed. For the requests $Iv$, their units are distinct by nonadjacency of the $v$. Each of $B_e,E$ can affect at most one such unit by the outside vertex observation, or Lemma 6 for virtual $E$. They cannot directly consume $Iv$ as both miss $I$. At every other such unit the changes through $t$ cause at most one root conflict and no remote conflict. Consequently at most two of the ordinary connector demands can fail. Together with the single possible partner request in $K$, this proves the bound of three.

## Local checks

Run `python3 -B eqgeom-local.py` with Python 3.10 or later and assertions enabled. The [local checker](eqgeom-local.py) enumerates the 4 and 15 maximum local packings on four and five vertices. It checks 24 and 240 rooted $E$ choices, 72 and 780 choices each for $N$ and the consolidated $P$, 12 and 90 outside choices, and 120 disjoint root and remote cases and 30 disjoint remote pairs in five-cliques. These tests supplement the graph argument and do not verify the global exchange.

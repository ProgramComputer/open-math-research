# One-mark owners as four-cliques inside a packing exchange

Structural lemma, 26 December 2026 UTC. Use the notation of [the direct proof](direct.md), [the two-mark cover](donor-geometry.md), and [the two-demand bound](two-units.md). No claim about the full conjecture. No formal verification.

## Objective

A one-mark owner is charged two by buying its unique mark and its opposite spoke. Its two other positions act as virtual connectors. The direct proof supplies all needed demand geometry except for bounding the degree at competing distinguished slots. Here are the parts that work without any degree hypothesis and local restrictions on how a virtual connector can block the larger exchange.

**Conditional transfer.** Use the two-mark cut at the core owners, with enlarged demands including the virtual connectors. The [modified face budget](mixed-budget.md) transfers its theorem if we can prove that at $h=2$ distinguished slots on one face, every uniform core owner there has degree at most three. At $h=3$ the same bound is needed, with a stronger bound of two at two of the slots. The [unequal-tip proof](unequal-virtual.md) supplies the entire $h=3$ argument and part of the $h=2$ argument. The [equal-tip proof](equal-geometry.md) supplies the rest.

Indeed the direct proof gives the two roles, the same nonuniform independence and the opposite-face exclusion. The distinct partner-slot statement remains true. If two partners on the same slot have the same private vertex, the additional demand in [the argument](uniform.md#2-geometry-at-a-preferred-position) uses the very same connector and is an enlarged demand with equal tips. With opposite orientations the common residual neighbor contradiction works for an ordinary connector. For a virtual connector the analogous triangle has two owner edges including the unmarked connector and a third edge in $R$, forbidden by the ordinary pair exchange. Donor Lemma 2 and the joint selection lemma use only unit and owner geometry. In particular the exclusion of $av$ from $R$ in that lemma uses $ab$ and $bv$, a core position and a spoke, regardless of whether $ad$ is virtual. The independence of all random choices and all purchases thus work without a change.

## 1. Additional separations at a virtual connector

Take a demand $ijd$ with core owners $X=ijx$, $Y=idf$ and virtual connector $jd$ belonging to a one-mark owner $D=jdw$. Their tips are $t,v,z$ respectively. The units $U=xtpq$ and $V=fvpq$ supply the common label. No uniformity is needed at either $X$ or $Y$ for Lemma 1. In the subsequent lemmas $X$ is uniform with preferred position $ij$.

Use adjacency only in $R$. All three owners and the tips have the distinctness properties of a three-owner demand. In particular $z$ is adjacent to $j,d,w$ and distinct from $t,v$. Write $K_D$ for the four-clique on $D$ and its tip, remembering that $jd$ is an unmarked position, $wz$ is unused, and just one of $jz,dz$ is packed.

**Lemma 1.** The auxiliary vertex $w$ is adjacent to none of $i,j,x,t,d,f,v$. The tip $z$ is adjacent to none of $i,x,f$. Neither $w$ nor $z$ lies in $U$ or $V$.

**Proof.** The edges $wj,wd$ are owner edges. If $wt$ or $wv$ were residual there would be a second tip on $wj$ or $wd$, respectively. If $wx$ were residual, $wjx$ would be an ordinary pair. By the first exchange its two indicated positions have a common label opposite the packed spokes $dz,it$ in distinct units. The two endpoints of this label would both be common residual neighbors on the owner edge $id$. Similarly a residual $wf$ gives an ordinary pair $wdf$ forcing $jz,iv$ opposite one label, impossible on $ij$. A residual $wi$ gives the ordinary pair $ijw$ at $X,D$. It forces $dz$ to be packed opposite $pq$ in a four-clique distinct from $U$. But $d$ cannot be adjacent to $p$ since $df$ is an owner edge with tip $v$ and $pf$ is residual. This proves the last exclusion for $w$.

The tip $z$ is not adjacent to $i$ by uniqueness on $ij$, nor to $x$ or $f$ by uniqueness on $jx,df$ respectively. Each of $w,z$ is outside the two units, since each misses one of their private vertices and differs from it. $\square$

**Lemma 2.** Across the enlarged demands at $X$, different virtual connectors have distinct auxiliary vertices. If two of them use the same one-mark owner, the assertion refers to their respective auxiliary vertices.

**Proof.** Suppose $D_1=j d_1 w,D_2=i d_2 w$ supply two virtual connectors with common auxiliary vertex $w$. Their roots differ because both the unmarked connector and $w$ determine the owner triangle once the root is given. Indeed two such owners at root $j$ would share $jw$, hence coincide and give the same connector. Two distinct virtual connectors at the same owner cannot have the same auxiliary vertex. Thus we have the displayed layout. The other core owners are $Y_1=i d_1 f_1,Y_2=j d_2 f_2$. The third terminals $d_1,d_2$ are distinct, or a core edge would be a virtual connector.

The triangle $ijw$ with owners $X,D_1,D_2$ requires at least two marks by localization. Hence at least one of $jw,iw$ is marked, say $jw$. It follows that $d_1 w$ is unmarked. In the triangle $i d_1 w$, localization now puts the two other positions $i d_1$ and $iw$ opposite one common label. Indeed $D_1$ cannot supply the marked position or the two auxiliary marks. But $i d_1$ has label $pq$, so the spoke $d_2 z_2$ of $D_2$ is packed opposite $pq$ for its tip $z_2$. This makes $d_2$ adjacent to $p$, impossible since $d_2 f_2$ is an owner edge of $Y_2$ and $p f_2$ is residual. $\square$

**Corollary 3.** At the two fixed roots consider all edges $wz$ from the virtual demands, calling these edges protected and assigning each to the root $j$ of its connector. The auxiliary vertices $w$ are all distinct and outside the set of all tips $z$. No protected edge lies in a unit through either root.

Indeed a tip is adjacent to its own root, whereas each auxiliary vertex is adjacent to neither root. Both statements now follow from Lemmas 1 and 2.

## 2. Counting contacts at ordinary and virtual sources

For each root consider any family of genuine units through that root. They can include the request units for the connector or for the partner, after replacing a virtual connector $jd$ by the page $jwz$ at $D$. This replacement requires both $jz$ and $wz$ to be freed. Count as a **contact** at a root either a shared edge with one of those units or a protected edge at that root.

**Lemma 4.** Let $E$ be a genuine unit outside both roots. At each root it has at most one contact. Contacts at opposite roots are disjoint if $t$ is outside $E$.

**Proof.** For an ordinary contact use the outside vertex observation at the root. Suppose $E$ contains a protected edge $wz$ at root $j$. Then $z$ is the only neighbor of $j$ in $E$. Another neighbor would be a second common neighbor on the owner edge $jw$. So there is no ordinary contact there and any second protected edge there must be $w'z$ with the same tip. If the same one-mark owner supplied both protected edges then $ww'$ would be an owner edge, impossible in $E$. Otherwise two owners of equal tip share $j$ and have the connector $ww'$ between them, forbidden by the first pair exchange.

Two ordinary contacts at opposite roots cannot intersect outside $t$ by uniqueness at $ij$. A protected edge at $j$ misses all units through $i$, since $w$ and $z$ both miss $i$. Two protected edges at opposite roots are disjoint by Corollary 3 and the fact that $z=t$ is impossible. $\square$

**Lemma 5.** We can include the edge $dz$ from any virtual connector when that edge too is unused among the contacts of Lemma 4. A contact is counted per distinct physical edge, regardless of how it arises.

**Proof.** Each such extra edge has $d$ adjacent to neither root since $jd$ and $id$ are both owner edges. It is part of a one-mark owner meeting its root $j$ with tip $z$. Thus the argument of Lemma 4 applies without change. The edge could agree with the protected edge of a different demand from the **same one-mark owner**. Indeed a vertex $d$ cannot equal an auxiliary vertex from a different one-mark owner, as both edges to the roots are already in its own one-mark owner and its core partner. $\square$

**Lemma 6.** Consider a distinct one-mark owner $D'$ with tip $l$ replacing a virtual connector in a comparison demand. Assume $D'$ and $l$ avoid both roots and $l\ne t$. The two unused spokes of $D'$ together have at most one contact with the root units or the edges counted in Lemmas 4 and 5.

**Proof.** Write the spokes as $hl,gl$. If both are in true units through the roots, the roots are the same since they are adjacent to $l$. That root then gives a second common residual neighbor on $hg$. If both are edges counted in Lemmas 4 and 5, the common endpoint $l$ must be the tip of both or the auxiliary or third terminal of both, since the latter vertices are adjacent to neither root. The second possibility is excluded by Lemma 2 and the distinct-terminal observation in Lemma 5. In the first possibility the two one-mark owners at the same root and tip $l$ cannot coincide, since then $hg$ belongs to both that owner and $D'$. If distinct, the triangle on the root and $h,g$ gives a three-owner triangle with all tips equal.

Finally suppose $hl$ is in a true unit at a root, while $gl$ occurs in Lemma 4 or 5. Since $l$ is adjacent to the root of the true unit, it is the tip in the second occurrence, which has the same root. Now $hg$ and the edge from this root to $g$ belong to owners of the same tip. The residual edge from the root to $h$ gives a forbidden ordinary pair. $\square$

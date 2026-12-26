# No unavoidable edge after an endpoint equality

Proposed continuation of [the support theorem](full-support.md), 26 December 2026. Use its hypotheses and notation. The graph $W$ is a smallest exceptional graph with $h=\nu(W)$. The matching $M$ of size $m>0$ in the link at $v$ has endpoint set $X$. The edges of the link off $M$ that touch $X$ are covered by a set $C$ of $m$ vertices. The graph

$$
B=W-M-\lbrace vx:x\in X\rbrace
$$

is near-tight with packing number $h-m$, and all vertices except possibly $v$ lie on its triangle support.

**Theorem 1.** No edge of $B$ is used in every maximum triangle packing of $B$.

An unavoidable edge would turn $B$ into a classified graph on just one further deletion. In such a graph every covered member of the matching has an alternative triangle avoiding the units. Two of these triangles can often be used to free spokes for an extra triangle at $v$. The key point is to preserve one triangle on the unavoidable edge at the same time.

## 1. The base edge and its pages

Suppose $g=ab$ is unavoidable. By [Shi's one-edge lemma](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L2397-L2414), $F=B-g$ is classified with $\nu(F)=h-m-1$. Its triangle components are units, four-cliques or five-cliques. Call each triangle of $B$ containing $g$ a page, its vertex off $g$ the tip, and its two other edges the sides. Write $R$ for the union of the **vertices** of the pages. At least one page is free, meaning both sides belong to no unit of $F$.

A unit of $F$ meets at most one page in an edge. Indeed it misses an endpoint of $g$, and an outside vertex sees at most one vertex of the unit in $F$. Call a unit meeting a page in an edge attached and the remaining units isolated. An isolated unit is a triangle component of $B$. For an attached unit the only exposure in $B$ is its side on that page. The vertices off this side belong to no other attached unit. For example, with side $at$, another unit through $a$ shares at most $a$, and a unit through $b$ cannot contain any other vertex because $b$ already sees $t$ in this unit in $F$. Let $P$ denote the triangle component of $B$ consisting of the pages and the attached units.

Any two vertices of $R$ are at distance at most two in $P$. The same holds between any vertex of $P$ and any vertex of $R$. Hence an isolated unit meets $R$ in at most one vertex. If it contains a vertex of $P$ it can contain no **other** vertex of $R$, since their edge would belong to $P$.

No unit of $F$ contains $v$. Otherwise its vertices off $v$ would all be unmatched. No edge between them could gain an exposure on restoring $W$, since every new triangle off $v$ requires a matching edge. At most one such edge was exposed in $B$. This violates the matching condition on unexposed edges from the [triangle deficit](triangle-deficit.md) and [five-clique exposure](five-exposure.md) theorems.

## 2. The available alternative triangles

For $xx'\in M$ call a triangle $xx'p$ with $p\ne v$ an option and call $xp,x'p$ its marks. Say that $xx'$ is covered if $x$ or $x'$ belongs to $C$.

**Lemma 2.** Each covered member of $M$ has an option with neither mark in a unit of $F$ or equal to $g$. When there is only one page, the option may also avoid both sides of that page.

**Proof.** A minimum triangle cover of $B$ together with $M$ and the spokes to $C$ costs precisely $2h-1=\tau(W)$. Thus no minimum cover of $B$ can hit every option at a covered member. Otherwise omit that member.

For the fixed member, each unit of $F$ sees at most one mark over all options whose marks avoid $g$. Indeed an endpoint outside the unit has at most one neighbor inside in $F$. We may pay this mark in a minimum cover of the unit. Take these covers together with $g$, a minimum cover of $B$. The first assertion follows.

If there is only one page it is free, so $P$ is a triangle. Now work directly with the components of $B$. The same outside-neighbor rule applies even to $P$, so one may choose a minimum cover of $B$ paying every option mark on the triangle support. $\square$

Call options as in Lemma 2 clean, requiring avoidance of the whole page when there is just one. A clean option on $xx'$ with $x\notin R$ can meet at most one page in an edge, since only $x'p$ can be a side. Hence a clean option at such $x$ always leaves a page available.

A maximum packing consists of one page and optimum packings in all units of $F$ avoiding the sides used by that page, with the $m$ triangles at $v$ on $M$ added for $W$. We may use **any** page. A four-clique can avoid one edge, or two adjacent edges, by taking a face. A five-clique can avoid any two edges by leaving a four-cycle unused. All augmentations below begin with this construction.

## 3. An isolated unit reaching outside the link

For an isolated unit $U$ put $A=V(U)\cap N_W(v)$ and $t=|A|$. As in [Section 1 of the classified remainder proof](no-classified-endpoint.md), at most one vertex of $A$ is unmatched and at most one lies outside $C$. Every new exposure off the edges internal to $A$ uses a matching edge at a vertex of $A$, which can provide at most one such exposure. Thus $t\ge3$ for a four-clique and $t\ge4$ for a five-clique.

Suppose $U-A=\lbrace d\rbrace$. Call $x\in A$ active if $xd$ is exposed. At least $t-1\ge2$ vertices are active, and each is matched to a vertex $x'$ with $x'd\in E(B)$. Moreover $x'd$ lies on a triangle of $B$, since $d$ is outside the link and only one of the at least two triangles of $W$ on this edge can be lost.

Take an active $x$ and a distinct $z\in A\cap C$ outside $R$. If $z$ is matched to $z'$, take a clean option $zz'p$. We want to replace the matching triangles at $v$ on $xx',zz'$ by

$$
xx'd,\qquad zz'p,\qquad vxz.
$$

If $z$ is unmatched, omit its matching triangle and its option. This is an augmentation if we can retain an optimum packing of $B$ avoiding the old edges used. In $U$ avoid the two adjacent edges $xd,xz$. In the matched case the tip $p$ is outside $U$ since $zp$ avoids the unit. Also $p\ne x'$ since $x'$ already sees $d$ in $U$ in $B$. The new triangles are edge-disjoint. In the unmatched case $vz$ belongs to no unit of $F$ and no page. It suffices to find a page avoiding the clean option, if present, and pack the units and this page avoiding $x'd$.

If $d$ is outside $P$, choose $z$ first, using $|A\cap C|\ge2$ and $|U\cap R|\le1$, and take any different active $x$. Then $x'd$ belongs to another isolated unit. We can avoid it there and take any page avoiding the clean option. This proves $d\in V(P)$.

Now **all** of $A$ is outside $R$. If some $x'd$ is neither $g$ nor a side, it belongs to a unit $V$ distinct from $U$. It can be avoided with any page unless $V$ is an attached four-clique and $x'd$ is opposite its attached side. Indeed all other such units either have just the one edge to avoid or can avoid both by Section 2. Thus any active $x$ in this case must give the stated opposite edge. This can happen for at most one $x$, since $d$ would belong to the private pair of that attached unit. In particular some active $x$ gives an edge of a page.

Suppose first there are at least two pages. If all active edges $x'd$ are on pages we can choose one that is a side. If an active edge is opposite an attached side, $d$ is private and off $R$, impossible now that another active edge is on a page. So take a side $x'd$ and a distinct $z\in A\cap C$. It suffices to choose a page other than the one containing $x'd$ that avoids the clean option at $z$, as we may then avoid $x'd$ in its unit if necessary. This fails only if an option is present and its mark $z'p$ is a side of a different page.

Here $p$ cannot be a neighbor of $d$ in $P$. Otherwise $dzp$ would expose $dz$ already in $B$. Thus $d$ and $p$ are distinct tips and $x',z'$ are the two endpoints of $g$. Use the three displayed triangles and also $vx'z'$ **instead of** packing a page. This costs no additional triangle from a unit, since the single mark $x'd$ can be avoided, and $x'z'=g$. The four triangles replace the two matching triangles and the page, an augmentation.

Finally suppose there is just one page. No attached unit exists and all active edges $x'd$ must be on that triangle. There are two such vertices $x,z$, with $z\in C$ after relabeling. Take the same four triangles, with $vx'z'$ in place of the page. The option at $z$ avoids the whole page. This again augments. We have ruled out every isolated unit with a vertex outside the link.

## 4. An isolated unit entirely in the link

Assume $U=A$. First let $U$ be a four-clique. The same exposure count as in [Section 3 of the classified remainder proof](no-classified-endpoint.md) applies. In $W$ the clique $U$ together with $v$ is a five-clique. At least four of the six edges of $U$ must be exposed outside this five-clique. Hence each $x\in U$ is matched and its mate $x'$ has an old neighbor $p_x$ in $U$. The four supplied edges $xp_x$ form a directed four-cycle.

If $U$ misses $R$, use the four options $xx'p_x$ and the two triangles through $v$ on the diagonals. Retain a free page. Every other unit of $F$ sees at most one of the four old edges $x'p_x$, because their ends in $U$ are distinct. These edges miss the free page. We have gained six triangles at the cost of the four matching triangles and one in $U$.

If $U$ contains $r\in R$, fix a page through $r$. Take two different covered positions $x,y\in U\cap C$ off $r$, available since $|U\cap C|\ge3$. Their clean options miss that page. Indeed neither can have tip $r$, and no other vertex of the page sees a member of $U$ other than $r$ in $B$. The two options cannot conflict. Since both tips are outside $U$, a conflict would require the tips $y',x'$ respectively, where $x',y'$ are the mates. Then $y'$ sees $x$ and $x'$ sees $y$, contrary to the directed four-cycle. Replace the two matching triangles by these options and $vxy$, packing $U$ to avoid $xy$. This augments.

Now let $U$ be a five-clique. If $U$ meets $R$ at $r$, choose a page through $r$ and clean options at all matched members of $U\cap C$ off $r$. They miss this page as above. If an unmatched vertex $z$ is present off $r$, use any of the chosen options at $x$ with $vxz$. Indeed $vz$ is outside the page and the units, and $U$ can avoid $xz$. Otherwise we have at least three chosen options. Some pair is edge-disjoint, as a conflict requires each tip to be the mate of the other position. Use that pair at $x,y$ and $vxy$ as above.

Suppose $U$ misses $R$. If $z$ is unmatched, one clean option at a member $x\in U\cap C$ and any page avoiding it suffice, together with $vxz$. Hence all vertices are matched. Fix clean options at four distinct members of $U\cap C$. Some page avoids at least two of them, since each option meets at most one page and all avoid a unique page if there is only one. If two of the options are edge-disjoint and miss a common page, augment as above.

In the remaining case two of the options conflict, say those at $x,y$. They have tips $y',x'$, respectively. Take any third chosen option at $z$ and a page avoiding it. Instead of the option at $x$, use $xx'y$. The old edge $x'y$ is a mark of the clean option at $y$ and lies on no page since $y\notin R$. Thus we may take $xx'y$, the option at $z$ and $vxz$, avoiding $xy,xz$ in $U$. The option at $z$ cannot use $x'y$ since neither end belongs to its matching edge. Again we have an augmentation.

## 5. The free tip

There are no isolated units, so $P$ is the entire triangle support of $B$. By [the support theorem](full-support.md) every vertex of $W$ other than $v$ lies in $P$. A free tip $q$ has degree two in $P$. It is within distance two in $P$ of every other vertex of $P$, so it has no further neighbor there in $B$. If $q\ne v$, one possible edge to $v$ and at most one matching edge give degree at most four in $W$, impossible.

Thus $v$ itself is a free tip. Its only neighbors in $B$ are $a,b$. Hence the only unmatched vertices in the link at $v$ are $a,b$. Adding $ab$ to $M$ leaves all remaining link edges covered by $C$, contrary to [the weak endpoint bound](weak-endpoint.md). This proves Theorem 1. $\square$

# Covering all two-owner demands among type 3 owners

24 December 2026. Partial result, [Independent agent-assisted review](review/README.md) passed. ProgramComputer with OpenAI Codex. No priority claim and no formal verification. The [original question](https://doi.org/10.1007/BF01787705) is open.

## Setup and result

Fix a maximum packing of $k$ edge-disjoint triangles in a finite simple graph $G$. Use the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/1c3456db79bb7c0cb28be6e7c8f74ed6a59dc53e/topics/tuza/connections/packing-units/units.md) and the tip and local lemmas listed in [Sources](sources.md). A unit is a four-clique with one packed triangle and three unused edges, or a five-clique with two packed triangles and four unused edges. Packed triangles outside all units are exceptional owners. Let $D$ be the union of their edges, and put $R=G-D$. A type 3 owner $X=abc$ has a tip $t$ with $at,bt,ct$ in $R$. The tip lemma implies that $t$ is the unique common neighbor in $R$ of any two vertices of $X$. In particular it is outside $X$. For this note call $at,bt,ct$ its spokes. The spoke $bt$ is opposite $ac$.

Choose any family of $r$ type 3 owners. Write $m$ for the number of exceptional owners outside this family. A pair demand is any triangle with one edge of each of two chosen owners and the third edge in $R$. The third edge is its connector. Use **all** these demands, before choosing unit covers.

**Theorem.** We can prescribe one edge in each chosen owner so that every pair demand contains a prescribed edge. We may use these prescriptions and all three edges of each of the other $m$ exceptional owners to obtain

$$
\tau(G)\le 2k+m-\lceil r/2\rceil + b,
$$

where $b$ is the minimum number of additional edges needed to meet the triangles with edges from three chosen owners which avoid the prescriptions. The prescriptions are constructed before defining $b$. In particular if there is no such three-owner triangle and $r\ge 2m-1$, this implies Tuza's inequality. Neither the number of pair demands nor the number of cycles in their graph is bounded here.

The essential step is to show that through different edges of one chosen owner, two pair demands cannot be edge-disjoint. A single edge can then clear all the requests at an owner of high degree. We give all the simultaneous changes of packing below.

## Local facts

Every triangle of $R$ lies in a unit. Distinct units share at most one edge and every shared edge is unused by the packing. A unit's packed edges are used by its own packed triangles only. A packing in a unit can therefore be changed without meeting unchanged packed triangles outside that unit. When several units change, it suffices to avoid simultaneous use of their shared edges and to keep all specified edges in $R$ free.

We use the following observations.

1. Units containing different vertices of a single type 3 owner share no edge. They cannot contain both vertices, and every common vertex would have to be the unique tip. We use this separation repeatedly.
2. For units sharing an edge, no edge of $R$ joins their two private parts (the respective set differences). Indeed if the common edge is $pq$ and the private vertices $b,d$ are adjacent, at least one of $bp,bq$ is packed because $pq$ is unused and unused edges have no triangle. Say $bp$ is packed. The triangle $bdp$ would lie in a unit containing $bp$, hence in the unit through $b,p,q$, contrary to the choice of $d$.
3. To free at most two edges incident with one vertex, change only the units packing those edges. A single unit can avoid both. If there are two different required units, each contains just its own required edge, since packed edges belong to unique units. Any shared edge is incident with the common vertex, so have one unit avoid it too. If only one required edge is packed and its unit contains the other, avoid both there. This rule applies to a collection of changes separated as in observation 1. A four-clique avoids any incident pair by omitting the common vertex. A five-clique avoids even an arbitrary pair by taking a common vertex off their endpoints and finding a perfect matching on the other four vertices that avoids both edges. At most two of the three perfect matchings are forbidden.
4. By the local lemma in the forest proof, for two chosen owners $vab,vcd$ every connector between $\lbrace a,b\rbrace$ and $\lbrace c,d\rbrace$ uses the same endpoint on the first side. Applying it on the other side gives **at most one** pair demand between these owners.

Every chosen owner has at least one packed spoke. Otherwise it itself lies in a four-clique unit.

## First exchange

Let $X=vab$ and $Y=vcd$ have tips $t$ and $s$, and let $vac$ be a demand, so $ac$ is its connector. Neither tip belongs to either owner, since the edge to $v$ is in $R$. Then

* $t\ne s$,
* there are four-clique units $B=\lbrace b,t,p,q\rbrace$ and $L=\lbrace d,s,p,q\rbrace$ sharing $pq$,
* the spokes $bt,ds$ are packed and opposite $pq$ in these units.

First, if $t=s$, take a unit through the triangle $act$ in $R$. Free $ac,ct$ there. Free $vt,bt,dt$ in the units packing those edges. Units through $v,b,d$ are separated from the first unit by observation 1 using $a$ or $c$. Those through $v$ are also separated from those through $b,d$. The last two edges $bt,dt$ use observation 3. We can now replace $X,Y$ by $vac,vbt,cdt$, impossible.

For different tips try $vac,vbt,vds$. Free $ac$ and the two incident edges $vt,vs$. The units required for these two jobs are separated from each other and from all units through $b,d$ by observation 1. It remains to free $bt,ds$. No unit contains both since $bs$ in $R$ would give the common neighbor $s\ne t$ of $v,b$. Both spokes must be packed, else they can be freed. Their two units must share an edge, else again they can be freed. If either unit can also avoid the shared edge, the changes succeed. By observation 3 both units must therefore be four-cliques, and the shared edge must be opposite each required spoke. This proves the first exchange.

## Second exchange

Suppose two demands through distinct edges of $X=zab$ are edge-disjoint. Name them $zac$ and $zbe$. The other two owners are distinct by observation 4. Use the notation

$$
Y=hcd,\quad \lbrace h,g\rbrace=\lbrace z,a\rbrace,\qquad
Z=jef,\quad \lbrace j,i\rbrace=\lbrace z,b\rbrace.
$$

Thus the connectors are $gc$ and $ie$. The tips of $X,Y,Z$ are $t,s,u$, respectively. All of $c,d,s,e,f,u$ lie outside $X$. For the tips this follows from $hs,ju$ being in $R$. Also $s,u\ne t$ by the first exchange, and $c,e\ne t$ since $hc,je$ are packed. We do not assume that labels from $Y$ and $Z$ outside $X$ are distinct.

The first exchange gives four units

$$
B=\lbrace b,t,p,q\rbrace,\quad L=\lbrace d,s,p,q\rbrace,\qquad
A=\lbrace a,t,l,n\rbrace,\quad M=\lbrace f,u,l,n\rbrace.
$$

The shared edges are $pq,ln$. The four opposite edges $bt,ds,at,fu$ are packed. Units $A,B$ intersect just at $t$ by observation 1. We will free $ds,fu$ in $L,M$ respectively. Each such change uses the shared edge. The following details identify exactly when that matters.

* Neither $p$ nor $q$ is adjacent in $R$ to $a$ or $z$, since these vertices have only $t$ as a common neighbor with $b$. Neither $l$ nor $n$ is adjacent in $R$ to $b$ or $z$.
* Neither $d$ nor $s$ belongs to $A$, as these private vertices of $L$ have no edge in $R$ to $t$ by observation 2. They cannot equal $t$. Hence $L$ is disjoint from $A$. Likewise $M$ is disjoint from $B$. In particular $L\ne M$ since $M$ meets $A$. Any intersection of $L,M$ lies in $\lbrace d,s\rbrace$ and cannot include both since $ds$ is packed.
* No unit through $a$ or $z$ shares an edge with $L$. Indeed such a unit cannot contain $p$ or $q$, and $ds$ is packed in $L$. A unit through $b$ sharing an edge with $L$ must be $B$. By observation 2 it contains neither $d$ nor $s$, so it contains $b,p,q$. The corresponding statements for $M$ follow by interchanging the two demands.

Try to replace $X,Y,Z$ by the four triangles

$$
zac,\qquad zbe,\qquad hds,\qquad jfu.
$$

In addition to $ds,fu$, the required edges of $R$ are

$$
gc,\quad hs,\quad ie,\quad ju.
$$

They attach once to $a$, once to $b$ and twice to $z$. By observation 1 the three groups of units are separated. At $a$ and $b$ the single prescribed edge is not $at$ or $bt$. If packed in $A$ or $B$, it can be avoided together with $ln$ or $pq$, respectively, as it is incident with that shared edge. Otherwise leave $A$ or $B$ unchanged and free the edge in its packing unit if necessary. At $z$ use observation 3. All these changes avoid simultaneous use of an edge with $L,M$. The proposed four triangles have distinct required packed edges of the removed owners. The only possible repeated edge in $R$ is at $z$. Indeed $ds,fu$ are distinct packed edges and lie outside $X$. If there is no repetition then we have a packing improvement.

### A repeated edge at $z$

Two connectors cannot repeat by hypothesis. Up to interchanging the demands, $h=z$, $g=a$, and we have one of the following cases.

1. $j=z$, $i=b$ and $s=u$.
2. $j=b$, $i=z$ and $s=e$.

The [review](review/README.md) gives a shortcut for case 2. The edge $bs$ would belong to $Z$, with two distinct common neighbors $p,q$ in $R$ by $B,L$. This contradicts uniqueness on that edge. We retain the direct repair as a check.

Change $hds$ to $cds$. Keep $ds,fu$, the connector $ac$, the assignment at $b$ (respectively $be$ or $bu$) and the remaining assignment at $z$ (namely $zs$). The new assignment $cs$ is distinct from all of these. In particular $c\ne f$ in case 1 by edge-disjointness of $Y,Z$ through $z$, and $s=e$ is different from $f,u$ in case 2. We check the units through $cs$ before repacking.

Let $C$ be any unit containing $cs$. It shares no edge with a unit through $z$ or with $L$ by observation 1 for $Y$. In case 2 it shares none with $M$ or any unit through $b$ by the same observation for $Z$, since $s=e$.

In case 1, $C$ and $M$ both contain $s=u$. They are distinct, since $c$ is different from $f$ and cannot equal $l$ or $n$ by $ct$ absent in $R$ (otherwise $zc$ has tips $s,t$). If they share an edge, have $M$ avoid it with $fu$ by omitting $s$. This still uses $ln$ as required. No unit $U$ containing $be$ shares an edge with $C$. The edge $ce$ cannot be in $R$ by the same-tip exclusion applied to $Y,Z$ (they already share $z$, so $c\ne e$). The edge $bs$ cannot be in $R$ by uniqueness of $t$ on $zb$. Thus $e\notin C$ and $s\notin U$, contrary to observation 2 for the edge $es$ if $U,C$ share an edge.

Finally the assignments $ac,cs$ are incident at $c$ and can use observation 3. Any unit through $ac$ is not $A$, since $ct$ in $R$ would give a second tip on $zc$. If a unit used to free $ac$ also contains $cs$, it is one of the units $C$ just treated. A separate unit through $ac$ is separated from units through $b,z$ and from $L$, and it cannot share an edge with $M$ unless it is $A$. At most one unit containing $cs$ needs to be changed by the prescription rule of observation 3. Thus the instruction at $M$ in case 1 is consistent. The four new triangles are now feasible in both cases, a contradiction.

This proves that two pair demands on different edges of a chosen owner must have the same connector. The conclusion does not rule out such pairs.

## Integral assignment and savings

If all demands at an owner use just one owner edge, prescribe that edge and discard the demands met. For any remaining owner whose original demands use different edges, **every** original demand has the same connector. Compare two on different edges, then compare each further one with a demand on a different edge. For a fixed connector the owner contains exactly one of its endpoints, so at most two demands use it. The remaining demand graph therefore has maximum degree two. Orient each path consistently and each cycle cyclically. Prescribe the tail's edge for each directed demand. Each owner now has at most one prescription. At owners with none, choose an edge opposite any packed spoke. Every prescribed edge is opposite a packed spoke by the first exchange or the last choice.

Buy every prescribed edge and request its opposite spoke in the unit containing that packed edge. A unit with $N$ requests counted with multiplicity and $w$ packed faces can cover itself and all its requested edges at cost at most

$$
2w+\lfloor N/2\rfloor.
$$

For a four-clique buy its packed face (all three edges) if $N\ge2$. For a five-clique buy both packed faces (six edges) if $N\ge4$. These choices cover all unit triangles since the unused edges form no triangle. For smaller $N$ use an opposite pair in a four-clique or a split into a pair and a triple in a five-clique. The former can include one specified edge and the latter any two. If $N=3$ in a five-clique add the third edge if needed. Multiple requests for one edge require only one purchase.

This pays the chosen owners and all their pages by opposite pairs, and all pair demands by the prescriptions. All triangles within $R$ are paid by the units. Buy all three edges of the other $m$ exceptional owners. Pay $b$ further edges for the residual three-owner triangles. The total is at most

$$
2(k-m-r)+r+\lfloor r/2\rfloor+3m+b
=2k+m-\lceil r/2\rceil+b,
$$

as claimed.

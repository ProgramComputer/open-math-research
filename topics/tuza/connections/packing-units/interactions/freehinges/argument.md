# When every chosen page has a hinge outside the legs

Reviewed partial theorem, 24 December 2026. This is a case of the
[pure type-one question in AI Math Experiments, TUZA-18](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md).
The argument starts from the
[earlier two-mark reduction](https://github.com/ProgramComputer/open-math-research/blob/cdadbd94e7a283f2a9f6b2097c97eaa8b6907a53/topics/tuza/connections/packing-units/interactions/roles/argument.md)
and removes its exclusion on a triangle of three bases. [Independent review](review/review.md)
passed. The [exchange checks](checks.md) are supplementary.
There is no formal verification or priority claim.

## Statement

Let $P$ be a maximum packing of edge-disjoint triangles in a finite simple
graph. Its members are called owners. Color each packed edge blue and each
other edge red. A page is a triangle with exactly one blue edge. Assume each
owner has pages on exactly one of its edges, the base. Direct its two
remaining edges, the legs, from their common vertex, the apex, to the two
base endpoints. Write $v:zt[x]$ for the owner $vzt$ with base $zt$ and
chosen page $xzt$. Its hinge is the pair $vx$.

**Theorem.** Suppose one can choose a page of every owner so that each
hinge is absent or is a base. Then all triangles have a cover consisting
of the bases and at most $|P|$ legs.

The choice is fixed throughout the proof. There is no separation of vertex
roles. In particular, a tip used by one owner can be an apex or base
endpoint elsewhere. The hypothesis excludes packings in which some owner has only pages
with leg hinges.

We construct two covers together. A red connector between two incoming
legs allows us to choose a different leg in each cover. Most blue connectors
can be treated by pairing requests for the same leg. Two issues need further
work. A directed odd cycle requires an extra payment on a connector.
Three mutually linked apices can leave three requests with too little money
to pay for each separately. In that case a triangle of the connectors
requires a payment of its own. We show how to use that payment, even when
several such requirements depend on each other.

## Contacts and marks

Pay all bases. Two distinct owners meeting at a vertex share no other
vertex. Their chosen pages can share only a red edge. If the tips agree,
a shared edge occurs exactly when the shared vertex belongs to both bases.
If the tips differ, a shared edge would put each tip on the other base.
The common vertex then lies on neither base, since otherwise its edge to
the corresponding tip would be both red and blue. But a common apex would
give a leg hinge. This proves that intersecting owners have pages with a
shared edge exactly for equal tips and a common base endpoint.

Every triangle still needing payment has two or three legs of distinct
owners. An all-red triangle augments the packing. A single blue edge is
a base, and two edges of the same owner determine its whole triangle.
A chosen page of a contributing owner avoids the triangle. Indeed, if it
uses the triangle's red edge, that edge joins the base endpoint of the
contributing leg to the page tip, so the other leg is its hinge. Replacing
the contributing owners by their chosen pages and the triangle increases
the packing unless two pages share an edge. Thus the triangle has a unique
head $z$ with legs $v\to z,w\to z$ whose owners have equal tips.
Two such heads would require four legs.

Call this triangle a **contact**. Its connector $vw$ is either red or a
leg. In the red case mark both incoming legs red. In the blue case name
the ends so that $v\to w$, and mark $v\to z$ blue. Then $w\to z$
is its partner leg. Each mark records a single contact, so several marks
can occur on a leg. Colors of marks refer to connectors. The marked legs
themselves are blue.

### The two-mark reduction

Suppose $A=v:zt[x]$ is marked on both legs, via $B=w:zb[x]$ and
$C=u:td[x]$. All apices are disjoint from the base endpoints of these
owners. The former have no red edge to $x$ and the latter do. Uniqueness
of the owner of $zt$ gives $b\ne t$ and $d\ne z$.

If $w\ne u$ and $b\ne d$, replace $A,B,C$ by

$$
vzw,\qquad vtu,\qquad xzb,\qquad xtd.
$$

For every distinct blue connector owner, remove it and insert its page.
Such owners are additional owners at apex $v$. Their pages omit $v$ and
$x$. Indeed $vx$ is no leg, and a partner apex on the connector owner's
base has no red edge to $x$. These pages miss the inserted red edges and
are disjoint in edges from one another by the common-apex rule. The four
displayed triangles are edge-disjoint. This augmentation proves
$w=u$ or $b=d$.

If $A$ has two witnesses $w:zb[x],u:zc[x]$ at $z$, then $w\ne u$
and $b\ne c$. By the preceding calculation, a witness at $t$ must share
an apex or a secondary base endpoint with each. After interchanging the
two, it must be $u:tb[x]$. Replace the four owners by

$$
vzw,\qquad vtu,\qquad uzb,\qquad xtb,\qquad xzc
$$

and treat connector owners as above. Here $uzb$ uses the two unused
$u$-legs and the base $zb$. The other edges are distinct since
$z,t,b,c$ are distinct and disjoint from the apices. This is another
augmentation. Consequently an owner marked at both legs has exactly one
mark at each.

### The mark at the opposite end

Take a blue contact at $z$ with connector $v\to w$ and owners
$A=v:zt[x],B=w:zb[x]$. Let $D$ own $vw$. Suppose $B$ has a mark at
$b$ via $H=h:br[x]$. If $r\ne t$, then the mark must be red and $D$
must have tip $h$.

To prove this, remove $A,B,H,D$ and insert

$$
vzw,\qquad wbh,\qquad xzt,\qquad xbr,\qquad
\text{the page of }D.
$$

If $w\to h$ is a leg, also remove its owner and insert its page.
Here $h\ne v$, since $vw$ points out of $v$, and $r\ne z$ by
uniqueness of the base $zb$. The four explicit triangles are disjoint
in edges. Both possible connector pages omit $x$ as before, and the
owners meet at $w$, a base endpoint of one and the apex of the other.
Their pages therefore cannot conflict. Only the red connector $wh$
could cause a conflict, and only if $D$ uses $h$ as tip. This proves
the assertion. In particular an opposite blue mark requires $r=t$.

## Three contacts that must be handled together

Consider a blue mark at $z$ of an owner marked at both ends with
**distinct partner apices**. The two-mark reduction gives

$$
A=v:zt[x],\qquad B=w:zb[x],\qquad C=u:tb[x],\qquad
v\to w,\qquad vu\text{ red or }v\to u.
$$

If $B$ has a blue mark at $b$, the opposite-end calculation forces its
partner to own $tb$, hence to be $C$. We get $w\to u$. Now $vu$
cannot be red, because the legs $v\to w,w\to u$ have no common head.
Thus $v\to u$. We call these three contacts a **group**. Use both
orders of the two legs of $A$ when finding the groups. Write

$$
T_1=vzw,\qquad T_2=vtu,\qquad T_3=wbu,\qquad Q=vwu.
$$

The connectors of $T_1,T_2,T_3$ are respectively

$$
e_1=vw,\qquad e_2=vu,\qquad e_3=wu.
$$

They form the additional contact $Q$, with connector $e_1$, marked leg
$e_2$ and partner leg $e_3$. The following facts determine the available
payments.

1. $A$ has exactly the two blue marks indicated. $B$ has no mark at $z$.
   Indeed, if it did, comparison with the mark at $b$ forces either the
   owner of $zt$, which cannot be a witness since $v\to w$, or a partner
   with apex $u$ at $z$. The latter would give $A$ a second mark at $z$
   via $v\to u$. At $b$ the only possible blue mark of $B$ comes from
   $C$. A red mark there cannot come from $C$, so its partner apex must
   be the tip of the owner of $vw$ by the opposite-end calculation. Such
   a red mark is unique, since that partner leg ends at $b$.
2. $C$ has no blue marks. At $b$ a blue mark opposite $T_2$ would
   require $u\to w$. At $t$ one opposite $T_3$ would require $u\to v$.
   Each of its legs has at most one red mark by the same opposite-end
   calculation, since the alternative bases $zb$ and $zt$ would give
   these same forbidden partners for a red connector.
3. The groups have pairwise disjoint lists of contacts $T_1,T_2,T_3$.
   Their first owners $A$ are determined by either of their marked legs.
   Such an owner fixes both partners, and the leg between their apices
   determines which is $B$. A second owner $B$ with a blue mark at $b$
   fixes $C$ at that mark and then $A$ by the base $zt$. The three
   roles are distinct by the numbers of blue marks. A third owner $C$
   may be used more than once.

In particular, for a blue mark of a doubly marked owner with distinct
partner apices **outside** these groups, its partner owner cannot have
a blue mark on the opposite leg. If the partner has a red mark there, it
cannot be via $C$. Indeed $wu$ red would make $vwu$ either a page on
$vw$ or a triangle whose two legs point out of $v$. Thus in this case
the owner of $vw$ has the red partner's apex as its tip. There is
at most one such red mark because the tip determines the partner leg
at $b$.

## The exchange on a directed cycle

We record a fact for use when several of the last type of blue marks
form a directed cycle. All contacts in the cycle have the same head
$z$ and the same chosen tip $x$. Their incoming legs in cyclic order are
$v_i\to z$, with connectors $v_i\to v_{i+1}$. Each owner is marked
also at its other leg, with a different partner apex. Suppose all these
marks at $z$ are outside the groups above.

The other mark of each owner is red by the last paragraph applied to
the preceding contact. Write the owners and red partners as

$$
v_i:z t_i[x],\qquad h_i:t_i t_{i+1}[x],
\qquad v_i h_i\text{ red}.
$$

The owner of $v_i\to v_{i+1}$ must have tip $h_{i+1}$.
Indeed the opposite red mark of its partner gives precisely this
conclusion. The cycle has length at least four. Length two would need
opposite orientations of one edge, and length three would be a triangle
of legs without a common head. The $v_i$ are distinct, and the $t_i$
are distinct by the uniqueness of a base $zt_i$.

**Cycle claim.** Write $D=v:wa[h]$ for a connector owner with
$v=v_i$ and $w=v_{i+1}$. If the other leg $va$ has a mark, that mark
is unique and blue, with connector $v\to z$. In this case $vw$ has no
blue mark of its own.

For four successive positions use the names

$$
A=v:zt[x],\quad B=w:zb[x],\quad K=k:zr[x],\quad M=l:zd[x].
$$

Write $C=u:tb[x]$, $H=h:br[x]$, $N=n:rd[x]$ for the first three red
partners, so $vu,wh,kn$ are red. The first two connector owners are
$D=v:wa[h]$ and $w:ks[n]$. The vertices $z,t,b,r,d$ are distinct and
have red edges to $x$. The cycle apices and red partner apices have no
red edge to $x$. No red partner apex can be a cycle apex. That would
force a loop, a second mark at $z$ on a cycle owner, or a red edge
coinciding with a prescribed blue connector. In particular $u\notin\lbrace w,k,l\rbrace$ and
$n\ne v$.

Suppose $va$ has a mark via $L=p:aq[h]$ with $vp$ red or $v\to p$.
The hinge $ph$ is absent or a base, so $p\ne b,r$ since $hb,hr$
are legs. Also $p\ne w$ since $wa$ is a base. We prove the claim
by excluding two cases.

**First case.** Suppose $p\ne z$. Put $y=p$. Remove $A,B,H,D,L$ and
try to insert

$$
vzw,\qquad whb,\qquad xzt,\qquad xbr,\qquad vay,\qquad haq.
$$

Here $vzw$ and $whb$ use the two different legs of $B$. The pages
$xzt$ and $xbr$ use distinct bases and disjoint red sides. The triangle
$vay$ uses the other leg $va$ of $D$ and the leg $ay$ of $L$. The
page $haq$ of $L$ misses $wh$ since $a,q\ne w$ by ownership of $wa$.
Its two red sides miss the $x$-pages since $h$ lies on neither. If $vy$
is red, $v$ lies on none of the three pages, so the exchange already
increases the packing.

**Second case.** Suppose $p=z$ and the connector leg $vw$ itself has
a blue mark. The mark at $va$ now has connector $v\to z$. A partner at
$w$ cannot have apex $z$, since $w\to z$ is already a leg. The two-mark
reduction on $D$ therefore forces a partner $Y=y:wq[h]$ and a connector
$v\to y$. Here $y\ne z$ and $y\ne b,r$ by the hinge $yh$ of $Y$.
Remove $A,B,H,D,L,Y$ and try to insert

$$
zqw,\qquad haq,\qquad vyw,\qquad xzt,\qquad xbr,\qquad
vaz,\qquad wbh.
$$

The first triangle uses $zq,wq,wz$ from $L,Y,B$, respectively.
The triangle $vyw$ uses $vw$ from $D$ and $yw$ from $Y$. The triangle
$vaz$ uses $va,az,vz$ from $D,L,A$. The remaining legs in $wbh$ belong
to $B,H$, and its red side $wh$ misses the three pages just as in the
first case.

**Possible interference in either case.** For blue $vy$, let $F$ own
it. If $y=t$ then $F=A$, whose page is already listed. Its free leg
$vt$ can serve as $vy$ and we have an augmentation. Otherwise remove
$F$ and add its page. This is an additional owner at apex $v$ since
$y\ne w,a,z,t$. In particular, $y=a$ in the second case would put the
base $wa$ of $D$ in $Y$. All other owners removed in either exchange
are distinct by the prescribed apices, bases and tips.

The page of $F$ cannot use $wh$ since neither $w$ nor $h$ can be on its
base, by the leg $vw$ and the hinge $vh$ of $D$. It cannot use either
red side of $haq$. Indeed $h$ is also excluded as a tip of $F$, since
$yh$ is the hinge of $L$ in the first case and of $Y$ in the second.
Thus only $xzt$ or $xbr$ can cause interference. Since $vx$ is no leg,
this requires $F=v:yc[x]$. We know $y\notin\lbrace z,t,b,r\rbrace$. The endpoints
$z,t$ are already packed with $v$ in $A$, so $c=b$ or $c=r$.

If $c=b$, remove $B,D,K,F$ and the owner $w:ks[n]$ of $wk$. Insert

$$
wha,\qquad xby,\qquad vwb,\qquad ksn,\qquad kwz,\qquad xrz.
$$

The connector pages $wha,ksn$ omit $x$ and cannot conflict since one
owner has $w$ on its base and the other has apex $w$. The other two
pages have distinct red edges since $y\ne r,z$. The two all-blue
triangles use different legs of $B$, with the remaining legs from the
other removed owners.

If $c=r$, remove $A,C,K,M,F$ and the owner $J=k:le[j]$ of $k\to l$.
Insert

$$
xyr,\quad xzd,\quad xtb,\quad vzr,\quad klz,\quad vtu,\quad lej.
$$

The first three pages use disjoint red sides. In particular $y\ne d$
since $N=n:rd[x]$ owns the base $rd$ and $n\ne v$, so $F$ cannot
also own it. The legs in the next three triangles are distinct.
The triangle $vzr$ uses $vz,zr,vr$ from $A,K,F$, while $klz$ uses
$kl,lz,kz$ from $J,M,K$. The page of $J$ avoids $x$. It cannot use
$vu$, since $l\ne v,u$ and $ej=vu$ would force either $e=v$ or $j=v$.
The former gives $k\to v$, making a directed three-cycle with
$v\to w\to k$. The latter gives $lv$ red, an extra mark of $A$ at
$z$ via $M$.

Each exchange increases the packing. Hence only $p=z$ is possible, and
then $vw$ cannot have a blue mark. The leg $z\to a$ determines its
owner, so this gives at most one mark at $va$. This proves the cycle
claim.

## Constructing the two covers

Give each owner two payment slots, one for each leg. One slot pays for
one leg in one cover. The naming of a slot records the budget, without
restricting which leg can be bought with it. Write the two covers as
cover zero and cover one. Repeated payments are harmless.

We require every contact to be covered in both covers. Impose one more
condition on each blue contact. Either its connector is paid in at least
one cover, or the same incoming leg is paid in both. Call this the
**extra condition**. Its purpose is to control $Q$ in a group.

### Immediate payments

First consider the owners playing the first two roles $A,B$ in a group.
Reserve three slots for that group, the two of $A$ and the slot of $B$
at $z$, where $B$ is unmarked. With the slot of $B$ at $b$, pay $wb$
in cover zero if it has no red mark. If it has one, use the red rule
below.

For the other owners apply the following rules in order, using the
original marks throughout. We never erase marks or withdraw payments.

* If a leg has several marks, pay it in both covers using both slots.
  Its opposite leg is unmarked by the two-mark reduction.
* If the owner has just one mark and it is blue, pay its leg in cover
  zero. Reserve the other slot for a second payment, usually the same
  leg in cover one. The odd-cycle step below specifies the sole exception.
* If the owner has one blue mark on each leg with the same partner
  apex, buy their common connector in both covers using both slots.

All remaining red marks, including the possible one at $b$ in a group,
occur at distinct legs with a slot each. For a red contact with both of
these slots available, pay one leg in cover zero and the other in cover
one. If only one of the slots is available, the contact is already covered
twice by the first rule. Pay the available leg once anyway. Thus every
red-marked leg has been paid in at least one cover.

The blue marks outside groups that are subject to none of the three
immediate rules have a slot each. Call these the **ordinary marks**. Each
belongs to an owner marked at both ends with distinct partner apices.
Use every unreserved slot at an unmarked leg to pay that leg in cover zero.
In particular each leg of a third owner $C$ in a group is paid at least
once, since its only possible marks are red.

### Pairing ordinary marks

For each ordinary mark, inspect its partner leg. If this leg itself
has an ordinary mark, draw an arrow to that mark. Otherwise the
partner leg is already paid in at least one cover.

To prove the last assertion, recall that the partner owner cannot have
a blue mark at the opposite end. This excludes the unused end of the
single-blue-mark rule, either end of the common-connector rule, and the
reserved slot at $z$ of a second owner $B$ in a group. It also excludes
any leg of a first owner $A$ in a group. If the partner had several marks
at the opposite end, at most one could be red by the opposite-end
calculation, so there would also be a blue mark there. This excludes
the unpaid end of the first immediate rule. The remaining alternatives
all give the asserted payment.

Process the ordinary marks off directed cycles in an order with
predecessors first. If either incoming leg has been paid in both covers,
nothing more is needed. Otherwise apply the following rule.

* If there is no arrow, pay the connector opposite an existing payment
  of the partner leg, using the mark's slot.
* If there is an arrow, use the two slots of the mark and its successor
  to pay the successor leg in both covers.

The order exists because the marks outside the directed cycles induce
an acyclic graph. A mark can have several predecessors. A slot used
by a predecessor has already resulted in two payments on the mark's
own leg. Thus the current slot is available whenever needed. The
successor cannot have been processed yet and its slot is also available
unless already used for such a double payment. Every contact treated here satisfies the
extra condition.

We are left with directed cycles. If a cycle already has a leg paid
in both covers, start at the next mark and proceed around the cycle
using the same rules. If no leg has been paid twice, all its slots are
still available. For an even cycle, pair successive marks and pay every
second leg twice. In either case each contact has an incoming leg paid
twice.

### Odd cycles

Consider a remaining odd cycle of length $m$. Its incoming legs have one
head since the arrows preserve the head. Their owners have a common tip
by the contact rule. The cycle claim therefore applies and $m\ge5$.
In its notation choose the first connector $vw$ and number the incoming
legs $0,1,\ldots,m-1$, starting with $vz,wz$.

First suppose $vw$ has been paid in some cover. Pay leg $0$ opposite
that payment. Pay legs $2,4,\ldots,m-1$ in both covers. This costs
$m$ slots. Every contact except the one from $0$ to $1$ has an
incoming leg paid twice. The exceptional contact meets the extra
condition through the payment of $vw$.

Suppose instead that $vw$ is still unpaid. The cycle claim forces $D$
to have just one mark, a blue one on $va$ with connector $vz$. In fact,
if $va$ had no mark, $vw$ would have been paid by the immediate rules
whether marked or unmarked. If $va$ has a mark then $vw$ has no blue
mark by the claim, and any red mark would already give a payment.
The leg $va$ was paid in cover zero, either by the single-mark rule or
as the marked leg of the third contact of a group. Its partner owner is
$L=z:aq[h]$.

We buy $vw$ in cover zero as follows.

* If $D$ is outside groups, use the second slot reserved for its single
  blue mark.
* Otherwise $D$ must be a second owner in a group, since it has one
  blue mark. That group has owners $y:wq[h]$, $D=v:wa[h]$ and
  $L=z:aq[h]$, with legs $y\to v,y\to z,v\to z$. In addition
  $y\to w$ is a leg. Thus $yz$ has two blue marks at $z$, through
  $v$ and $w$. Its owner cannot be a first or second owner in a group
  by the group properties. The first immediate rule already paid $yz$
  in both covers. Use the group's three reserved slots to pay $yv$ in
  both covers and $vw$ in cover zero. The group's first two contacts
  now have their connectors $yv,yz$ paid twice.

In either case proceed with the cycle payments just described, paying
$vz$ in cover one. This also finishes $vaz$, which has $va$ in cover
zero and its connector $vz$ in cover one. If the group rule was used,
$vaz$ is precisely its third contact. All three group contacts then
satisfy the extra condition, and we set this group aside as finished.

No such reserve can be needed twice. A second request for the same
owner's spare slot or the same group's reserve would involve the same
$D$ and its unique mark at $va$. That mark fixes $vz$, hence the
ordinary mark from which the cycle starts. Because each ordinary mark
has at most one successor, it belongs to at most one directed cycle.
Finish every other single blue mark outside groups by using its reserved
second slot on the marked leg in cover one.

### Resolving groups

Consider only unfinished groups. Their contacts $T_1,T_2,T_3$ are the
only ones left to treat. Each such group has three reserved slots.
The leg $wb$ of $T_3$ and the leg $ut$ of $T_2$ each have at least one
payment already. If $Q$ is covered in both covers with the extra
condition, we can finish a group as follows.

* If $e_1$ is paid at least once, complete its payment in both covers
  using at most one slot. Use one slot each to buy $e_2$ and $e_3$
  opposite an existing payment of $ut$ and $wb$, respectively.
* Otherwise $e_2$ or $e_3$ is paid in both covers, since these are the
  incoming legs of $Q$ and its connector is $e_1$. Buy $e_1$ twice and
  use at most one further slot on the remaining connector opposite the
  corresponding leg's existing payment.

In either case all three contacts satisfy the extra condition, since
each has a connector payment. To justify the order of these operations,
draw an arrow from a group to another group if the former's $Q$ is one
of the latter's $T_1,T_2,T_3$. The disjoint lists of group contacts give
outdegree at most one. There is no loop since $z,t,b$ differ from all
three apices. In a component ending without a cycle we can start at its
terminal group and work back. Its $Q$ was already treated outside groups
or in a group finished at the odd-cycle step. In particular the contact
$vaz$ in that step can serve as $Q$ here because its connector is bought
in cover one. All payments persist, even if the same contact is $Q$ for
several groups. If an odd-cycle payment finished a group belonging to a
cycle of groups, removing that group breaks the cycle. The predecessor
now has an already settled $Q$.

For a directed cycle of $k\ge2$ groups pool their $3k$ slots. Pay every
distinct first connector $e_1$ of these groups twice. For each group, the
$Q$ of its predecessor is some $T_j$ of the group. Their unique connectors
are the same, so $e_j$ is now paid twice. If $j=2$ or $3$, one additional
slot suffices for the other of these contacts, opposite its existing
leg payment. If $j=1$, use two such slots.

Let $s$ be the number of occurrences of $j=1$ around the cycle. Each
identifies the first connectors of two adjacent groups. If $s<k$, there
are at most $k-s$ distinct first connectors by contracting those adjacencies
on the cycle. Hence the total cost is at most

$$
2(k-s)+(k-s)+2s=3k-s.
$$

If $s=k$, all first connectors agree and the cost is at most
$2+2k\le3k$. Every group contact on the cycle now has a connector
payment. Finish the groups pointing toward the cycle in reverse order
of their arrows.

## Conclusion

All contacts are covered in each cover. Beyond the bases we used at most
two slots per owner across the two covers, so one cover uses at most
$|P|$ legs. This proves the stated special case.

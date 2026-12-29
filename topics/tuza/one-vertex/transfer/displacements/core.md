# Removing matched crowns before propagating missed alternates

Partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Independent agent-assisted review. No Lean or Rocq proof.

## 1. Objective

The [two forced reversals](route-boundary.md) cannot share one payment. But neither alternate needs to be paid if its own base is retained. At a dropped source one can often pay for restoring the base by omitting its active leg. This removal may lose another alternate, so repeat. Only ordinary contacts between restored sources then need extra payments.

Here we use a separate proof with no prescribed or optional leaves, request assignments, witness tests or designated orientation. A preliminary matching reduction of each row removes all obstructions involving an active opposite internal leg. It also reduces opposite requests with different incoming heads to a specific pair of paths on four vertices. We give the precise residual cost condition. Proving it in general remains open.

Take $F,U,M,x$ and a native packing as in the [path reduction](paths.md#1-reduction-to-a-graph-on-the-heads), with

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Call a leg active if it occurs in an internal ordinary contact, whose two tips are exposed. Require at most one such leg per exposed owner. There is no restriction here on contacts with an unexposed tip. We account for their actual covering cost.

## 2. Lists and comparison

Designate any collection of hard matching contacts, at most one per label. A hard matching contact has both legs inactive. Block the native owners using a designated leg. There is at most one such owner per tip. If $h$ owners are blocked on $w$ designated labels put $D=h-w$. The initial list consists of the remaining leg of each blocked owner.

Optionally use a collection of $p$ displacements at distinct blocked targets. At a selected target with remaining leg $aT$, use a triangle $abT$ on that leg and an inactive second leg $bT$. Require it to be an alternate, with its base different from that of the target. The second leg is either free, in which case delete the list entry, or belongs to an unblocked owner at $T$. In the latter case remove this native from the comparison and replace the list entry by its other leg. Require distinct source bases $ab$ for these alternates, each owned by a blocked or displaced owner. These are simultaneous conditions, allowing a cycle. Write $g$ for the number of free steps. The empty choice is allowed.

Let $R$ be the graph of internal ordinary contacts between final listed legs, with these legs as vertices. Its components lie within individual rows, a row meaning one fixed head. It is triangle-free since an exterior triangle would augment the native packing in $F$. Choose a common set of edges $C$ meeting **all** one-head contacts except possibly the edges of $R$, and put $c=|C|$. One can always do this by paying individual contacts. Typical choices are the designated labels, the active payments at unblocked undisturbed owners and the external contact payments. For example, designate a hard contact on each label admitting one and use no displacements. If the external contacts can be covered with one payment per unexposed owner in total, this gives $c\le q-D$. With displacements the corresponding target is $c\le q-D-p+g$ and the proof charges any excess explicitly.

Write $m$ for the ordinary matching size of $R$. Use all designated contacts, all unblocked undisturbed natives, the $p$ chosen alternates and a maximum matching of $R$ as ordinary triangles. They give a packing in $F$ of size

$$
r=q-D+g+m.
$$

Indeed the chosen alternates use distinct bases freed by omitted natives, and their legs occur at distinct target tips, avoiding designations and the final listed legs. Every listed leg is still free. A matching between listed legs uses distinct exterior labels because at most one entry occurs at any tip. These labels are all ordinary.

## 3. Reduction of the rows

In a row, choose an independent set $I$ of vertices and all its neighbors $P$ in the current graph, such that there is a matching from $P$ into $I$ saturating $P$. This configuration is a crown. Delete $P\cup I$, count $|P|$ contacts toward the matching, and buy all legs of $P$ in both covers. This includes deleting isolated vertices at no cost and a leaf together with its neighbor at cost one.

**Lemma 1.** A crown reduces both the matching number and the vertex-cover number by exactly $|P|$. Repeating until no nonempty such $I$ remains leaves a graph in which every nonempty independent set has strictly more neighbors than members.

*Proof.* Any matching meeting the removed set uses at most $|P|$ such edges since each meets $P$. The specified matching to $I$ can be combined with any matching outside. Every vertex cover meets the $|P|$ disjoint specified edges, and taking $P$ suffices with any cover of the remaining graph.

If the strict inequality fails, take a nonempty independent set $I$ of least size with $|N(I)|\le |I|$. Write $P=N(I)$. If a subset $P'\subseteq P$ has fewer neighbors in $I$ than its size, remove those neighbors from $I$. The remaining set is nonempty, has size greater than $|P|-|P'|$ and has neighbors only in $P\setminus P'$. Also at least one neighbor was removed since $P'$ is nonempty. This contradicts the minimal choice of $I$. Thus Hall's condition gives the required matching. $\square$

Let $d$ be the total number paid in crown removals. Let $R_0$ be the remaining graph and $b_0,m_0$ its vertex-cover and matching numbers. Thus $m=d+m_0$. Write $k$ for the number of rows having edges in $R_0$. Every vertex in $R_0$ has degree at least two. The usual triangle-free estimate gives $b_0\le2m_0-k$. In each nonempty row the endpoints of a maximum matching cover every edge. One can omit an endpoint of a chosen matched edge because distinct unmatched neighbors on both ends give an augmentation and a shared one gives a triangle.

## 4. Restore bases along missed alternates

The base cover buys all $q$ bases, $C$, the $d$ crown purchases and a minimum vertex cover of $R_0$. This costs at most $q+c+d+b_0$.

The spoke cover initially buys all $q$ bases, $C$, the $d$ crown purchases, the original remaining leg at each of the $p$ selected targets, and one spoke for each of the $k$ residual rows. At each vertex of $R_0$ buy its displayed leg and drop its native base unless this base supplies a displacement. Let $e$ count residual vertices whose bases supplied displacements. Their bases stay and their legs are paid as well. Thus the initial cost is at most

$$
q+c+d+p+k+e,\qquad e\le p.
$$

Count each purchase separately, so that removing a leg purchase never erases a separate purchase of the same edge. There is no requirement to pay for a leg already bought twice. For the simpler bound above it suffices to keep the redundant copies in the count. The spoke triangles and all natives are covered. There may be uncovered alternates and head triangles.

Whenever an alternate is missed, restore its dropped base and cancel the leg purchase made for that base. Repeat to closure. Each operation costs zero and permanently decreases the number of dropped bases. It cannot uncover a spoke or a native triangle, since the omitted leg belonged to the native whose base was restored. Let $Z$ be the vertices of $R_0$ restored this way, and let $J$ be the graph on the heads consisting of the bases still dropped.

Every newly missed one-head contact is in $R_0[Z]$. Indeed $C$ and the crown purchases persist, and every other edge of $R_0$ has a retained leg. If $\delta$ is the vertex-cover number of $R_0[Z]$, these losses cost at most $\delta$. All remaining head triangles are covered for $\tau(J)$. Each edge of $J$ is free in the comparison, because its owner was blocked or displaced and its base supplied no step. Thus $r+\nu(J)\le q$.

## 5. Exact residual condition

**Theorem 2.** Define

$$
s=(2m_0-b_0-k)+(p-e)+2(q-D-p+g-c)+2(q-r-\nu(J)).
$$

Then

$$
2\tau(F+xU)\le4q+\tau(J)-2\nu(J)+\delta-s.
$$

In particular the usual head reduction follows if $\delta\le s$. In an edge-minimal putative counterexample to Tuza's inequality among all graphs, even $\delta\le s+1$ suffices by integrality. One can replace $k$ by the number of spokes actually needed, for example the size of a vertex cover of the graph on the originally dropped bases. Any other saving relative to the two stated purchase counts improves the criterion by the same amount.

*Proof.* Adding the two estimates gives

$$
2(q+c+d)+b_0+p+k+e+\delta+\tau(J).
$$

Substitute $r=q-D+g+d+m_0$ and rearrange. For the minimal-counterexample application $J$ is a proper smaller graph in the nonempty case. The assertion for $k$ follows since the only missing spoke triangles require a spoke at an endpoint of an originally dropped base. $\square$

If $c\le q-D-p+g$, every term of $s$ is nonnegative. Thus independence of $Z$ in the residual rows already suffices. Only the ordinary edges induced by the restored vertices can require additional payment. The last term of $s$ records the unused packing capacity even after all the remaining head triangles are included.

## 6. What the reduced rows rule out

Use all residual vertices even if a particular one has not dropped its base. For an owner $abR$ represented by $aR$ in $R_0$, consider an alternate $abT$. A neighbor $aS$ in $R_0$, on base $ah$, gives a clean witness $aRS$ if $bhT$ is not native. Distinct neighbors have distinct outside heads $h$ by uniqueness of bases. At most one neighbor fails cleanness because $bT$ has at most one owner. Every residual vertex therefore has a clean witness for each alternate.

**Lemma 3.** For every such alternate the leg $aT$ is packed. If its owner is $acT$, there is no internal ordinary contact on the opposite leg $cT$.

*Proof.* The first assertion is [exchange 2](../heads/REVIEW.md#2-rank-exchanges). With a clean witness $aRS$ at $abR,ahS$, the alternate cannot have $T=S$ since $bRS$ would activate $bR$ as well. If $aT$ were free, replace these two owners by $aRS,abT,xah$. If $bT$ is packed, also move its owner to the spoke triangle on that base. Its other head avoids $h$ by cleanness, so this would augment the packing with spokes.

Suppose $cTV$ is internal with partner $cdV$. We have $d\ne b$ since otherwise $bTV$ would activate both legs of $cdV$. For a clean witness with $h\ne d$, [exchange 3](../heads/REVIEW.md#2-rank-exchanges) forces $dbT$ native, giving ordinary $dTV$ and again activating both legs of $cdV$. Thus every clean partner head must equal $d$. There is just one such neighbor. Since $aR$ has degree at least two in $R_0$, a second neighbor $aP$ must be dirty with base $aj$ and native $bjT$.

By minimum degree $aP$ has another neighbor in $R_0$. That witness is clean for $ajT$, since $bjT$ already owns $jT$. Applying the same argument to $ajT$ forces this additional neighbor to have base $ad$ as well, hence to be the very leg $aS$. The three ordinary labels $RS,RP,PS$ give an exterior triangle, impossible. $\square$

In particular a straight request from either reduced row never faces the active-opposite obstruction in the exposed case. This conclusion uses no local witness test and no orientation choice.

**Theorem 4.** Fix an owner $acT$. Suppose there are residual alternates $abT$ from row $a$ and $cdT$ from row $c$. For each of these rows collect the incoming heads of **all** its residual alternates at this tip. The two sets are equal. Precisely the following possibilities remain.

1. Both sets consist of a single common head.
2. Both sets are the same two heads $b,k$. For some distinct $h,j$ outside $\lbrace a,b,c,k\rbrace$ with $hT,jT$ absent, the two residual rows contain the paths below, with vertices named by the other heads of their bases.

$$
\begin{array}{c|c}
\text{row }a & h-b-k-j\\
\text{row }c & j-b-k-h
\end{array}
$$

The middle vertices $b,k$ have degree exactly two in each residual row. Both $bT,kT$ are packed. If these legs belong to distinct owners $biT,klT$, the legs $iT,lT$ are internally inactive.

*Proof.* Identify the vertices in a fixed row by the other heads of their bases. Put $I=\lbrace u\notin\lbrace a,c\rbrace :uT\in F\rbrace$. In each of the two rows let $E_a,E_c$ be the edges of $R_0$ incident with at least one vertex in $I$, omitting edges $uv$ for which $uvT$ is native. Each incoming head appears in this edge family since at most one neighbor is dirty. Every vertex of the family lying in $I$ is an incoming head.

The two families are cross-intersecting. Otherwise two disjoint edges, one from each family, give [exchange 4](../heads/REVIEW.md#2-rank-exchanges). The clean witnesses have different labels because there is only one listed entry per tip. The outside heads are disjoint by assumption and avoid $a,c$ by base uniqueness at $T$. Thus the exchange applies, contradicting the rank with spokes.

If all edges of $E_a$ share a center $u$, any incoming head $v\ne u$ has just one clean neighbor. A second residual neighbor $w$ must give native $vwT$. Hence $w$ is incoming as well, has a clean neighbor and this must be $u$. This gives a triangle $uvw$ in the ordinary row, impossible. Consequently only $u$ is incoming, its degree is at least two, and its neighbors all lie outside $I$. Any edge of $E_c$ avoiding $u$ would have to contain two such neighbors, impossible since it must touch $I$. Thus the same argument forces just the incoming head $u$ in the second row. The case with the rows interchanged is identical.

Otherwise each family contains two disjoint edges, since a pairwise intersecting edge family with no common endpoint contains a triangle. The two disjoint edges of $E_a$ force every edge of $E_c$ to lie on their four vertices and meet each edge of this matching once. The disjoint pair in $E_c$ has the same vertex set and restricts $E_a$ in return. Thus the two supports are a common set $V$ of four vertices and the incoming heads are precisely $I\cap V$ on both sides.

Any neighbor of an incoming vertex in its full residual row lies in $V$. A clean neighbor does by definition, and a dirty neighbor is itself incoming because the two own a native at $T$. If there were three or four incoming vertices, the graph induced by $V$ in either row would contain a four-cycle. Indeed three incoming vertices have degree at least two within $V$. They have at most two edges among themselves and each has at most one remaining neighbor. Thus there must be two such edges, forming a path, and its ends must each meet the fourth vertex. In this triangle-free four-cycle two opposite vertices among the incoming ones have their entire neighborhood equal to the other two vertices. This contradicts strict expansion from Lemma 1. At least two vertices of $V$ are incoming since they meet two disjoint edges. There are therefore exactly two.

Name these $b,k$. The two disjoint edges on either side pair them with the two nonincoming vertices $h,j$. The matchings are different by cross-intersection. Neither row can use an edge of the other matching. Such an edge has a nonincoming end, so it would be clean and disjoint from the other edge of that matching. Minimum degree now forces the edge $bk$ on both sides, giving exactly the stated paths near their two middle vertices.

For the remaining packing assertions, write $abR,ahS,ckY,cbU$ for owners on the path edges $bh$ in the first row and $kb$ in the second. If $bT$ were free, remove those four owners and $acT$, and insert

$$
aRS,\quad cYU,\quad abT,\quad ckT,\quad xah,\quad xcb.
$$

If $kT$ has owner $klT$, move that owner to $xkl$ as well. These spokes are disjoint, since $hT$ is absent and $bT$ is free. The labels avoid $T$ by native-leg uniqueness and $hT,jT$ absent. This augments the packing. By symmetry both incoming legs must be packed.

Suppose now that the owners are distinct, $biT,klT$. If $iTP$ is internal with partner $irP$, the head $r$ has no leg at $T$, or $rTP$ would activate both legs of the exposed partner. Select the orientation of the two rows so that the clean partner $h$ of $b$ differs from $r$. This is possible since the alternative clean partner is $j$. Use exactly the preceding exchange, including the move $klT$ to $xkl$, and remove $biT,irP$ as well. Insert $iTP,xir$. The new ordinary label meets $T$ and is distinct from both previous ones. The new spokes avoid the others because $rT$ is absent and $r\ne h$, and $i$ is outside the listed path heads by leg uniqueness and $hT,jT$ absent. The exchange augments again. The argument for $lT$ is symmetric. $\square$

The paired paths need not be isolated components of the rows. The obstruction to a one-sided choice now has only the two middle incoming heads, even when the remaining rows have arbitrary size. This classification concerns potential alternates within the reduced rows. It does not ensure that an available payment at every such leg survives a designation.


## 7. Examples and reproduction

Run with Python 3.10 or later, assertions enabled, and the [shared rank routine](../local/rebuild.py) in place.

~~~sh
python3 -B core.py | diff -u core.txt -
~~~

An empty difference reproduces [the recorded outcomes](core.txt). The [checker](core.py) verifies all three ranks and the original incidence conditions. It explicitly finds the crowns, payments, restored bases and both covers, and checks the simultaneous comparison. It tests Lemma 3 and the two possible shapes in Theorem 4 directly on all residual rows in the examples.

* In the [rank-17 simultaneous obstruction](route-boundary.md) the two isolated row edges are crowns. No reversal is needed. Both covers have size 32.
* At rank 12 restoring $as$ removes the leg $aA$ and then forces the restoration of $au$ through $auA$. These marked vertices are independent. In the rank-13 example the marked vertices are adjacent and one extra ordinary payment suffices.
* The rank-15 example demonstrates a displacement into a crown. The original remaining leg $aU$ is paid in the spoke cover, and the displaced native $dsU$ need not drop its base to cover the row containing $dU$.
* The paired paths in Theorem 4 occur on a graph with all three ranks 23 and separate incoming owners $biT,klT$. They also occur at rank 24 with a common owner $bkT$. In both cases the four sources are restored. The two adjacent pairs of marked vertices cost two additional units.
* At rank 19 four consecutive vertices in a five-cycle lose their legs, costing two additional purchases. The row term, displacement term and common payment term in $s$ all vanish. The last term $2(q-r-\nu(J))=2$ pays the whole deficit exactly. The base cover alone costs 39, above the target of 38. The spoke cover costs 37.
* With all five vertices marked at rank 21, the bound misses the head reduction by one. The resulting covers still suffice by integrality. Selecting the displacement $asT$ in advance restores the full reduction. It pays $aT$ once and none of the five bases needs restoration.

The open step is to control $\delta$ against $s$ or to choose alternate steps and common payments that enforce the inequality. These examples and the structural classification do not prove unrestricted transfer.

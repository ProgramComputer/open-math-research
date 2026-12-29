# Paying both idle legs and deferring one kind of designation

Partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Independent agent-assisted review. No Lean or Rocq proof.

## 1. Purpose and statement

The [crown reduction](core.md) classified simultaneous demands at a receiver. We use this structure on a fixed system of ordinary witnesses. The main idea is that each unblocked idle owner has **two** allowances across the two covers. Neither allowance is necessary for its ordinary contacts. Giving both to the spoke cover permits both legs to be bought. Most matching labels can then be settled in advance. Only a label with exactly one idle owner and competing obligations needs an adaptive step.

Let $F$ be a finite simple graph, $U$ a set of heads, $x$ a new vertex adjacent precisely to $U$, and $M$ a matching on the exterior vertices. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q,
$$

with a fixed packing of $q$ native triangles in $F-M$, each on two heads and one exterior tip. A one-head triangle is a contact, ordinary if its exterior label is outside $M$ and a matching contact otherwise. A leg is active if it occurs in any ordinary contact. Require at most one active leg per native owner. An owner with no active leg is idle.

In each ordinary row at head $a$ take the graph of active legs $aR$, with one edge for each ordinary $aRS$. Assume there is a choice of edges in these rows, the **support**, satisfying the following conditions.

* Each exterior label is used at most once across the support.
* Each nonempty independent set in a support row has strictly more neighbors than members in that row. All active vertices of the row are included when checking this condition.

In particular each active leg has at least two support neighbors. No restriction is imposed on the size of rows, on the head graph, on matching contacts, on other unselected ordinary edges or on the actual row lists the procedure will construct. One sufficient choice is a spanning collection of odd cycles that are pairwise vertex-disjoint within each ordinary row and have no repeated label across the rows. In a single odd cycle a nonempty independent set has strictly more neighbors since no independent set can alternate all the way around it.

**Theorem 1.** Under these assumptions one can construct a graph $J\subseteq F[U]$ for which

$$
2\tau(F+xU)\le4q+\tau(J)-2\nu(J).
$$

Thus in an edge-minimal counterexample to Tuza's inequality among all graphs such a transfer cannot fail. The statement has no additional deficit or witness-compatibility test.

One may treat every tip as exposed. To see this, attach a new exterior pendant vertex to each originally unexposed exterior vertex and put the new pendant edges in the matching. No triangle of any of the three graphs is created. One can remove these new edges and vertices afterwards without changing any triangle, packing or cover cost.

## 2. The fixed demands

For every active owner $abR$ with active leg $aR$, each alternate $abT$ at a different tip gives a demand on $aT$, with other leg $bT$. This includes all potential sources regardless of whether their base will eventually drop.

**Lemma 2.** The demanded leg is packed, and its owner cannot be active on the opposite leg. At an idle owner $acT$ with demands on both legs, the incoming heads of the two sets of demands are identical. There is either one head or two. In the latter case both incoming legs are packed. If they are in distinct owners, their opposite legs are inactive.

*Proof.* Apply [Lemma 3 and Theorem 4 of the crown argument](core.md#6-what-the-reduced-rows-rule-out) with the chosen support in place of the reduced rows. Their proof uses only base uniqueness, the ranks, the one-leg condition, the row expansion, and distinct labels on different chosen edges. In particular the only role of the single list entry at a tip in those arguments is to guarantee distinct support labels. All tips here can be treated as exposed. The ordinary support is triangle-free since an exterior triangle augments the original packing. $\square$

At a tip where every active owner is unblocked and has its active leg paid, a demanded alternate having its other leg active is covered already. At an idle owner with demands on both sides, inspect only the remaining demands. A single common incoming head suffices for one purchase. In the two-head case with distinct incoming owners, both incoming legs are either active or belong to idle owners, since their opposite legs are inactive. In the two-head case with the same incoming owner, both incoming legs belong to an idle owner or one of them is active. This observation is the only use of the paired-path classification.

## 3. Settle most matching labels

A hard contact has two inactive legs. For each matching label, count the idle owners at **both** tips, including those not touching the contact being examined. Use these rules before any steps.

**A. A hard contact avoiding idle owners exists.** Designate one such contact. Block all its incident native owners. Both blocked owners, or the single one when one leg is free, have an active remaining leg. Buy the designated label in both covers. Every idle owner at its tips remains unblocked. Pay both legs of every such idle owner in the spoke cover and neither in the base cover. These tips will have no displacements.

**B. No hard contact exists.** Leave the label undesignated. Both tips remain entirely unblocked, and all active legs there will be paid in both covers. That covers every matching contact on the label. Give the idle owners both legs in the spoke cover as in A.

**C. Every hard contact touches an idle owner, with $s\ge2$ idle owners at the two tips.** Leave both tips unblocked throughout. Buy the matching label in each cover. We show that at most $2s-2$ further purchases suffice in the spoke cover for all demands on those idle owners, given the active purchases.

If some idle owner with two incoming heads on both sides has all its incoming legs paid under the initial policy of buying all active and idle legs, omit its two legs and keep the other idle purchases. The incoming legs belong to other owners. Every demand on every other idle owner still meets its own paid leg.

Otherwise every two-head case must have its two incoming legs at a common owner with one active leg. Indeed distinct incoming owners and idle common owners were covered by the preceding alternative. It costs at most one further payment to buy the remaining incoming leg, independent of all idle purchases. Every single-sided owner needs at most one purchase, and a two-sided owner with a single common incoming head needs at most one. Thus $s\le2s-2$ payments suffice.

The matching purchases and the further purchases together cost at most $2s$ in both covers combined. Contacts reaching active owners on these labels are safe by the unblocked active purchases. At a label of type A the remaining active leg of a blocked owner is handled in the live rows below.

**D. Every hard contact touches the unique idle owner $acT$ at the two tips.** There is at least one hard contact. Its other endpoint, if packed, belongs to an active owner and is on that owner's inactive leg. We decide these labels in Sections 4 and 5. If the label remains undesignated we have two purchases in total from $acT$ to pay for its matching label and the demands at its own legs.

For clarity, each rule uses actual purchases across two covers, not half-integral prices. At a designated label we always retain the one label purchase in each cover.

## 4. The one-idle-owner labels

At a label of type D with idle owner $acT$ delete from consideration all demands at this owner whose other leg at $T$ is active. When this label is left undesignated all those other owners stay unblocked. Even after designation every active purchase at $T$ will persist in the spoke cover, as verified in Section 6. The following situations exhaust what is left.

* If there is no remaining demand, leave this label undesignated and buy the label in both covers.
* If the remaining demands all reach $aT$ and every hard contact uses $aT$, leave the label undesignated. Buy its label in the base cover and $aT$ in the spoke cover. This pays every hard contact. The soft ones have an unblocked active payment.
* If all remaining demands reach $aT$ and there is a hard contact using $cT$, designate that contact now. The idle owner becomes an ordinary target with remaining leg $aT$.
* If the remaining demands reach both legs, they are precisely $abT,cbT$ with a common inactive other leg $bT$. Indeed there is no other idle owner at this tip. Thus when Lemma 2 gives two incoming heads, either both incoming legs have distinct active owners and are active themselves, or they belong to the same active owner and one has been deleted as already paid. In either event at most one head remains. Defer this label for now.

The two single-sided rules allow interchange of $a,c$. Every designation blocks exactly the owners whose legs are in the designated contact. There is only one designation per matching label. At a tip with a blocked active owner the remaining leg is its active one. Only blocked idle owners are targets in what follows.

## 5. Choose alternates together

Keep one permanent list entry per blocked owner, initially the remaining leg. A step from an active source $abR$ to the blocked idle target $acT$ with remaining leg $aT$ uses $abT$. Its other leg $bT$ is inactive. In the free case delete the target entry. Otherwise displace the owner $bdT$ of $bT$, replacing the entry by $dT$. This owner is active on $dT$ because $acT$ is the only idle owner at these tips and $bT$ is inactive. A step always has a fresh target tip.

A row is live if there is an ordinary contact between two permanent list entries in that row. This row test uses **all** ordinary edges, independently of the support used for Lemma 2. Source places are blocked active owners in live rows and permanently displaced owners. A source is available if it has no outgoing permanent or waiting step. Each permanent displacement will have its new leg incident to a permanent row edge, so it too lies in a live row.

Use the following rounds.

1. At a deferred label, designate a hard contact on $cT$ whenever the source of the opposite remaining demand $abT$ is available. Select the step $abT$ immediately. If its incoming leg is free make the step permanent. Otherwise hold it as a waiting step, reserving both source and target. Interchange $a,c$ for the other possible designation. There is just one idle owner on the label, so no simultaneous source conflict arises. Add the new blocked entries and process waiting promotions as below before the next designation.
2. When there is no such designation, form the bipartite graph of current available sources and unused ordinary targets from the third rule in Section 4. Join a source to a target for each remaining demand there from that source. Choose a maximum matching. Temporarily apply its steps jointly with all waiting steps.
3. Promote every free step and every step whose temporarily displaced entry touches an ordinary row edge of these temporary lists. Promote all such steps at once. After a designation, the same rule is applied to the waiting steps together, even before choosing another designation. If any step was promoted, return to the first rule. Otherwise keep the final matching as provisional and stop after checking that no deferred designation is possible.

**Lemma 3.** The procedure terminates with permanent steps on distinct source bases and target tips, and distinct final waiting and provisional displacements isolated in the joint temporary lists.

*Proof.* Each deleted original target entry belongs to an idle owner. It had no ordinary edge. Adding a newly blocked entry cannot destroy an edge, and every new edge on the temporary lists survives since both temporary endpoints are promoted. Thus all old live rows and every earlier source place persist. Every newly displaced owner is unblocked at a tip where an idle owner was blocked, and no prior active source place occurred there. A waiting displacement never supplies a source without first being promoted. A successful designation uses a new label, and a promotion makes a new target permanent. Finiteness gives termination. The absence of any possible promotion is precisely the asserted isolation, since free steps were always promoted. $\square$

If a deferred label is still undesignated, the two available payments suffice. When a dropped source needs $aT$, its source was available at termination, so no hard contact can use $cT$. All hard contacts then use $aT$. No dropped source can need $cT$ as well, since that would exclude the hard contact on $aT$ too. Buy the label in the base cover and $aT$ in the spoke cover. If no such demand is needed, buy the label in both covers. All decisions here can be based on the sources still available, before determining which bases will actually drop.

## 6. The two covers

Let $D$ be the number of blocked owners minus the number of designated labels. Write $p,g,w,l$ for the numbers of permanent steps, permanent free steps, final waiting steps and final provisional steps. Let $k$ be the number of live rows and $m$ the sum of their matching numbers on the permanent lists. Write $N$ for the number of blocked active owners of live rows.

Start both covers with every native base and every designated label. Allow two additional purchases for each unblocked owner across the two covers together. This gives a combined budget

$$
4q-2D.
$$

Use the unblocked idle payments exactly as specified by the label rules. Initially give every unblocked active owner one purchase of its active leg in each cover.

**Base cover.** Omit the active allowances for every permanent, waiting and provisional displacement. There are $p-g+w+l$ such owners. Their tips have designated matching labels. Every ordinary contact still requiring payment joins two listed legs on the joint temporary lists. In fact a displacement's incoming leg is inactive, and all removed target legs belong to idle owners. By Lemma 3 the remaining ordinary edges are exactly those on the permanent lists. The rows are triangle-free. In each nonempty row the endpoints of a maximum matching cover all edges, and one endpoint of a matched edge can be omitted since two different unmatched neighbors would permit augmentation and a common one would form a triangle. Thus at most $2m-k$ new purchases suffice.

**Spoke cover.** Retain all unblocked active payments, including all displacements. Buy the $k$ live spokes and the $N$ active legs of blocked active owners in live rows. Thus every ordinary contact is covered. An ordinary contact with two blocked endpoints puts them in a live row. For ordinary contacts meeting any unblocked owner its active leg was retained. At every designated type D label, all active purchases at the idle target's own tip $T$ are indeed present. The unique blocked owner at $T$ is idle and the others retain their active legs even if displaced.

For each permanent step buy its target's original remaining leg, except that at a designated deferred label buy the common incoming leg $bT$ of Section 4. The latter covers both possible remaining demands there. These purchases cost $p$.

Each permanently displaced owner is a source place and all outgoing steps use distinct source places. There are

$$
N+(p-g)-p-w=N-g-w
$$

available sources. Take a minimum vertex cover of the last bipartite graph, of size $l$ by König's matching theorem. Drop the bases of all available sources except those on its left part. On its right part buy the corresponding remaining legs of the ordinary targets. Thus the exceptions and right purchases together cost $l$ relative to dropping all available bases.

Every dropped base has its native active leg bought and its row spoke present. Its alternates are exactly among our original demands. Their receiving legs are packed by Lemma 2. If an active receiver is unblocked its required active leg is always paid. If blocked, that same leg lies in the source's live row and is paid among the $N$ purchases. An idle receiver is handled by its label rule. For an ordinary target it has either a permanent payment or the matching vertex-cover payment, since a dropped source cannot be in the left part. This check refers to the specific source of the alternate itself. The only possible exceptions are the waiting steps treated next.

At a waiting step $abT$ the base $ab$ is retained. Only $cbT$ may still be needed. The other possible incoming head in Lemma 2, if any, already has its active payment at $T$. Thus at most one obligation per waiting step is left.

## 7. The enlarged head graph and comparison

Let $H$ consist of the bases actually dropped. For each waiting step $abT$ whose opposite demand $cbT$ still needs coverage, add $ac,ab$ to $H$, obtaining $J$. These extra edges are outside $H$ since one is the idle receiver base and the other is reserved. They are distinct across the obligations by the distinctness of targets and sources and the difference in activity between those two categories.

Buy a minimum triangle cover of $J$ in the spoke cover. For an edge in $H$ retain that base. For each extra edge selected buy the common leg $bT$ of its unique obligation instead. Every triangle of $H$ meets a selected edge of $H$. The triangle $abc$ in $J$ for a waiting obligation forces coverage of $cbT$ by the purchase of $cb$ or $bT$.

In $F$ pack every designation, the natives of all unblocked owners except the permanent displacements, and the $p$ permanent alternates. These triangles are edge-disjoint. Each permanent source base is freed by blocking or a permanent displacement, and each step uses just the original target leg and the inactive free or displaced leg at its own tip. This gives $q-D+g$ triangles. The permanent row lists consist of free legs, and one entry per tip ensures distinct labels across all row matchings. Add $m$ ordinary contacts.

Every dropped base and every extra edge of $J$ is still free. The dropped bases came from available source places. The extra edges belong to idle blocked receivers and reserved waiting sources with no permanent outgoing step. Thus

$$
g+m+\nu(J)\le D.
$$

The combined purchase bound before the comparison is

$$
\begin{aligned}
4q-2D&-(p-g+w+l)+(2m-k)\\
&+k+N+p-(N-g-w)+l+\tau(J)\\
&=4q-2D+2g+2m+\tau(J).
\end{aligned}
$$

Applying the comparison proves Theorem 1. $\square$

## 8. Checks and scope

Run with Python 3.10 or later and assertions enabled. The [checker](fund.py) uses the small exact matching and cover routines in [core.py](core.py), and hence the [shared rank solver](../local/rebuild.py).

~~~sh
python3 -B fund.py | diff -u fund.txt -
~~~

An empty difference reproduces [the recorded results](fund.txt). Each input specifies native triangles, ordinary labels, matching labels and extra legs. The checker reconstructs all triangles, verifies the ranks and the support conditions, derives all demands, checks the consequences of Lemma 2, performs the designation and promotion procedure and checks both covers and the simultaneous comparison.

* The paired and split cases both use rule C. Each omits two legs at the same idle owner. The compression case uses the other branch of that rule.
* At rank 16 a provisional displacement is isolated. In the rank-21 version an extra neighboring entry forces promotion. In both cases the spoke cover alone is one over $2q$.
* At rank 26 the deferred label gives a permanent free step. At rank 31 it gives a waiting step with one opposite demand and a triangle in $J$. At rank 36 an extra entry forces promotion of the waiting step. Removing one pair of active matching contacts in the rank-31 graph instead leaves the label undesignated.
* A rank-14 example contains two ordinary contacts on the same label. The support omits those two contacts. The procedure still sees both.

The support condition controls all potential sources before any choices are made. It excludes, for example, a row with an isolated edge. The theorem removes the residual deficit test under its hypotheses. It does not establish unrestricted transfer or Tuza's conjecture.

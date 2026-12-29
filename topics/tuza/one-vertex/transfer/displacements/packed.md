# A packed common leg via a larger graph of heads

Partial result for Tuza #343, 29 December 2026 UTC. See the [independent agent-assisted review](paired-review/packed-review/review.md). No Lean or Rocq coverage.

## 1. Statement

Use [the immediate-step argument](joint.md) but allow the common incoming leg $bT$ to be packed. We impose only a condition protecting the common payment from paired dependencies.

**Test 3, equal incoming heads.** Suppose $abT$ and $cbT$ admit clean witnesses on different labels at a receiver $acT$. Require that the receiver have no ordinary contact on either leg. If $bT$ belongs to a native owner $bhT$, require that no internal contact pair the owners of $ab,ah$, and no internal contact pair the owners of $cb,ch$. A missing base counts as no pair. Keep the other tests unchanged.

There are no matching-contact restrictions at the receiver or its partner. The additional paired-dependency condition concerns only these two potential pairs at this particular receiver.

**Theorem 1.** Under these assumptions we can construct $J\subseteq F[U]$ satisfying

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J).
$$

Here $J$ may have more edges than the set of dropped bases.

The new difficulty is that a step $cbT$ with $bT$ already packed can displace the owner $bhT$ without contributing an ordinary contact. Keeping $cb$ then costs one and buying $bT$ might cost a second unit. We leave this step in reserve. Its omitted allowance pays for keeping $cb$. If $ab$ drops, we may have to cover its alternate $abT$ too. Instead of paying it immediately we record one extra head triangle $abc$. Both new edges $ac,cb$ are free in the comparison. Each appears for just one extra obligation.

## 2. Waiting steps

Let a receiver $acT$ be a candidate when it admits potential opposite clean requests on different labels. Let $B(acT)$ be the set of all common heads $b$ occurring in such pairs. Distinct incoming heads on opposite sides with distinct labels remain impossible by test 3 and the rank exchange. Thus if opposite requests are actually issued, they have a common incoming $b\in B(acT)$, as do all requests then or later issued at this receiver. An issued request from $ab$ with $b\in B(acT)$ protects only its own alternate at this tip. Indeed a paired dependency would require the native owner $bhT$ and the specific internal pairing excluded above.

An exposed candidate becomes irreversibly fixed if two different sources issue on one side or a source with incoming head outside $B(acT)$ issues. Otherwise call it flexible. The difference from the previous rule is that a packed incoming leg need not make the candidate fixed. Keep all issued requests, independently of source availability. Unexposed common receivers still need only one allowance to buy $bT$ when both requests occur.

Use the eligibility test of [Section 3 of the immediate-step argument](joint.md#3-time-the-designations). At a flexible endpoint $aT$ of a newly designated contact, an available source currently requests $cT$ through $cbT$. The following cases describe the treatment of this endpoint.

* For a free $bT$ take the immediate free step as before.
* For an internally active $bT$ no step is necessary. The owner $bhT$ is unblocked since $acT$ is the sole blocked owner at its tip. While this receiver stays flexible, every needed alternate there is covered by the active payment on $bT$. That owner cannot be a displacement at this tip while the candidate is flexible, because the incoming leg is active. If the receiver becomes fixed, the unused target takes the ordinary treatment. A designation-side request can no longer occur in this case because a request at $cT$ is already permanent.
* For an inactive packed $bT$ make a **waiting step** from the available source of $cbT$. Reserve the source and target. It uses neither another designation nor an immediate target purchase. During this waiting period keep the base $cb$. Temporarily replace $cT$ on the lists by $hT$, where $bhT$ is the displaced owner. If the step is promoted, use the ordinary permanent treatment.

As in the earlier proof, if both endpoints call for a step then the two sources are different. One common source would require both of its legs to be active. The availability test excludes previous permanent sources and now also excludes waiting sources.

### Resolving a waiting step

Process a waiting target as a selected tip when testing for ordinary edges, but omit its displacement from the comparison packing until promoted. Promote the step permanently whenever its displaced leg gains a row edge. In particular test all waiting entries together with the other temporary entries when applying the simultaneous promotion rule. Promote all waiting and provisional steps incident to any newly gained row edge. If a designation adds a new entry adjacent to a waiting leg, promote that waiting step before using the resulting edge to compute availability. Assign witnesses and issue requests as for ordinary promotions.

After processing these promotions, cancel any still-isolated waiting step whose receiver has become fixed. Restore its source to availability, return the original target to the ordinary unused unsupported targets and remove the waiting entry. There is no existing row edge at the entry. The original target is idle and has no ordinary contact either. The assigned witnesses and the supports of other steps persist. A fixed receiver cannot later need another waiting step at this designation. In particular the recorded request on its opposite leg remains a valid protection of the designation. Continue the designation and matching rounds as usual, updating statuses after each assignment round. A round with newly promoted provisional steps uses at least one previously unused tip. Each waiting reservation arises only at the designation of its tip and is resolved at most once.

Only permanently displaced owners and ordinary blocked owners and sponsors may serve as sources, exactly as before. A waiting displaced owner with an otherwise qualifying sponsoring contact would have a row edge and be promoted before the source test. It cannot be a final sponsor. None of its inactive unresolved status is used to justify another permanent step. An assignment of a new row edge involving a waiting tip is valid for precisely the same reason as before, since its blocked owner remains idle and unsupported. At termination the waiting legs and the final provisional legs are all isolated on the temporary lists. Thus the ordinary row graphs have the same edges as if neither group had displaced anything.

## 3. Covers before the enlarged head correction

Use the direct common-leg payments on unblocked flexible candidates from [Section 4 of the immediate-step argument](joint.md#4-payments-after-termination). Ignoring requests with unavailable sources is valid since a flexible owner has no paired dependency at its current incoming head. This is where the additional pairing test is used. Use the ordinary payment on a fixed owner. For a permanent step taken at a flexible owner buy $bT$ instead of its original target leg $cT$ if both sides issue, and otherwise pay $cT$. In the common case $bT$ need not be free. A permanent displacement at this tip uses that incoming leg only in the comparison packing.

At a waiting receiver $acT$, no payment is yet made for the target. Indeed the opposite source $cb$ is held in reserve, so $cbT$ is already covered. Every issued request at the designation leg $aT$ can only come from $ab$, with the same common $b$. If this base drops and the alternate is needed, leave the obligation $abT$ for Section 4. No other request depends on it. A direct payment for an unresolved paired collision elsewhere in the construction is retained as usual. In particular an alternate having no issued request and no clean partner relying on this receiver stays under the ordinary direct-payment rule.

Let $w$ be the number of final waiting steps, distinct from the earlier notation for designated labels. Retain $p,g,l$ for the permanent steps, permanent free steps and final provisional pairs. The only change in source availability is that $w$ more bases are held. Thus the bound on the spoke purchases before the head correction increases by $w$. Neither the $p$ permanent-target purchases nor the $l$ provisional charges include a waiting step. On the other hand the base cover can omit $w$ further unblocked allowances at the waiting displacements. Indeed their tips are designated and the associated listed vertices are isolated. Deleted original waiting targets have no ordinary contact. The cost changes cancel in the sum.

Special rows retain the same saving. In their row count the $w_i$ outgoing waiting steps simply add $w_i$ to the previous $o_i$ count. The unblocked active allowance at an active incoming leg at a flexible receiver is never omitted from the spoke cover, since the corresponding owner is not a permanent displacement. As before the reserved target purchase of a permanent step survives every special-row switch. A waiting candidate in a special source row retains its reserved source base. No active contact at this receiver can require an unpaid original target leg, since the owner was idle.

## 4. The enlarged graph

Let $H$ consist of the bases actually dropped before the final head correction. For each waiting receiver $acT$ where $ab$ is dropped and its alternate $abT$ is still needed, adjoin $ac$ and $cb$ to $H$. Call the result $J$. These extra edges have the following properties.

* Neither belongs to $H$. The first owner is idle and blocked. The second is a reserved source.
* The added edges are distinct across all waiting obligations. The receiver owners have distinct targets. The reserved source owners were selected injectively. A source owner is active, and a receiver owner idle.
* Both added edges are free in the comparison. An idle blocked owner supplies no permanent step. A reserved source is blocked, permanently displaced or a sponsor, and supplied no permanent step. The unblocked native of a waiting **displacement** is kept in the comparison. The ordinary matching uses no waiting entry and all its labels and legs remain available.

Consequently the comparison can pack a maximum family of head triangles of $J$, giving $g+m+\nu(J)\le D$ with the same ordinary count $m$ as in the paired proof. Take a minimum triangle cover of $J$. Buy its edges from $H$. For each cover edge outside $H$, buy the leg $bT$ for its unique associated waiting obligation instead. Every old triangle of $H$ was covered by an edge of $H$. Every waiting obligation gives the triangle $abc$ in $J$. Its cover therefore keeps $ab$ or buys $bT$, so $abT$ is covered. This costs at most $\tau(J)$ even if there are additional triangles in $J$. No obligation requires a correspondence for those additional triangles.

The earlier cover sum, with the waiting charges canceled, now satisfies

$$
2\tau(F+xU)\le4q-2D+2g+2m+\tau(J)\le4q+\tau(J)-2\nu(J).
$$

This proves Theorem 1. $\square$

## Remaining issue

At a packed common incoming leg $bT$, a separate paired alternate $ahT$ can have a dirty witness and depend on coverage at $aT$ through its partner $abT$. Paying only $bT$ would not protect it. The extra test precludes this dependence. Removing that test still requires an argument. The other local tests are also retained.

## 5. Reproduction

Run with Python 3.10 or later, assertions enabled and the [same rank routine](../local/rebuild.py) as in the immediate-step checks.

~~~sh
python3 -B packed.py | diff -u packed.txt -
~~~

An empty difference reproduces the [recorded outcomes](packed.txt). The [checker](packed.py) repeats the [earlier checks](joint-tests.md) and adds five examples. It computes all triangle sets and three packing ranks, constructs the two covers, checks their edges, and inserts the entire enlarged-graph packing in the comparison.

In the first three new examples add the native $bfT$ at the earlier rank-nine boundary, replacing the free $bT$. With no further changes all ranks become ten. The waiting receiver $acT$ leaves the comparison free to use $abc$, and the two covers have sizes 20 and 18. With a contact on $fT$ at an unlisted partner the waiting leg remains isolated. With a contact on $bT$ instead the existing active payment suffices. The rank-13 example promotes a waiting step because $fT$ has a contact on the ordinary lists. The final rank-15 example modifies the independent reviewer's change-to-fixed example. Some orders reserve the source for a waiting step and later release it when another request makes the receiver fixed.

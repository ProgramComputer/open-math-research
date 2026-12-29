# Independent review of packed common legs

29 December 2026 UTC. Agent-assisted review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) of [packed.md](../../packed.md), the [constructor](../../packed.py) and its [expected output](../../packed.txt). I used the [earlier paired review](../review.md) and [immediate-step review](../joint-review/review.md) for the unchanged parts of those arguments.

**Verdict.** The proposed conditional inequality passes under the stated local tests. I found no mathematical gap in the waiting-step rule or the enlarged head correction. The additional pairing test does real work. Section 5 gives a rank-nine example where deleting it leaves an uncovered alternate. The reduction does not settle unrestricted matching transfer or Tuza's conjecture. No Lean or Rocq verification.

## 1. Scope and the request rules

For a finite simple graph $F$, take heads $U$, a matching $M$ outside $U$ and a fresh vertex $x$ with neighborhood precisely $U$. Packing and covering use edges. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

with a fixed packing of $q$ two-head triangles in $F-M$. Each exposed owner has at most one leg in any ordinary contact. Only contacts between exposed tips count for internal activity and assignment. Retain [witness tests 1 and 2 and test 3 for unequal incoming heads](../../witnesses.md#1-what-must-be-controlled), in both orders of the receiving heads. For equal incoming head $b$ at $acT$ on distinct clean labels, the owner has no ordinary contact on either leg. If $bhT$ is native, exclude internal contacts pairing the owners of $ab,ah$ and those of $cb,ch$. No additional matching-label restriction applies there. The conclusion is existence of $J\subseteq F[U]$ with

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J).
$$

The rank with spokes forces every head edge to be native. In $F$ an exterior triangle or contact with no packed leg would augment the packing. For an ordinary contact with one packed leg we can move its owner to its spoke triangle and add the contact. Thus both ordinary legs have owners. The earlier clean exchanges still apply. In particular, potential opposite clean requests with different incoming heads and distinct labels are impossible by the tested four-head exchange. The supporting labels for **issued** opposite requests are always distinct because an ordinary label has just one assigned contact.

Consequently, if both legs ever receive requests, every issued request there uses the same incoming head in $B(acT)$. Each side has a unique source by base uniqueness. This proves irreversibility of the fixed status. It applies even when there are other potential requests on the same label as a potential opposite request. With incoming head in $B(acT)$, a partner depending on the payment for $abT$ would need exactly a native $bhT$ and an internal contact pairing the owners of $ab,ah$. The new test forbids this, and analogously at $c$. Therefore a flexible owner may ignore unavailable sources in its final payment. A fixed owner keeps the ordinary one-sided rules. At an unexposed joint receiver both requests cost just $bT$ from its own allowance. Its lack of ordinary contacts prevents any interference with external cancellations.

## 2. Timing, promotion and release

The hard-contact test uses currently available sources, before marks or the final matching cover. If both ends require reservations, the sources are distinct. For $aTY$ with receivers $acT,adY$, base uniqueness gives $c\ne d$. A common source would need its two different exposed legs at $c,d$ to support requests, violating the one-leg hypothesis. Earlier permanent or waiting sources are unavailable.

For a designation using $aT$, the request at $cT$ persists. The free case takes the earlier immediate step. For internally active $bT$ I read the rule as setting this target aside while it stays flexible, exactly as the constructor does. This detail is worth making explicit in the statement of the algorithm. No bipartite payment there can be essential while flexible. Every clean request to the remaining leg is then from the same $cb$, and $bT$ is already paid. Requests to the designated side, if any, are also paid by $bT$. A distinct dirty alternate must have its own direct payment or prompt a second clean source, making the receiver fixed. The unique blocked owner at the tip is $acT$, so $bhT$ is unblocked. With the target set aside, its active payment survives every special-row switch. If fixed status is reached, reinsert the target under the ordinary rule. The persistent request at $cT$ now excludes any request to $aT$.

In the inactive packed case, a waiting step selects a fresh unsupported tip. The idle receiver has no ordinary incident edge. Its replacement entry $hT$ is tested jointly with all other new entries. An edge gained there forces all its new endpoints to promote before source availability is computed. Its assignment works as in the path proof. An endpoint at a remaining blocked leg already gives the assigned contact by uniqueness of the active leg. Between selected tips the blocked owners are unsupported, so a competing blocked assignment is impossible. A contact between two newly listed displacements needs only one assignment, and each tip contributes just one list entry.

A new permanent row edge therefore survives. Cancelling an isolated wait after the receiver becomes fixed removes no edge and restores only an idle target. The waiting source is still a supported blocked owner, a permanent displacement or an unlisted sponsor in a live row. Conversion of a sponsor to a listed source preserves that category count. If a waiting displacement itself were a sponsor, its active contact would have a listed supported blocked partner, forcing promotion. It cannot be a final sponsor. Each designation creates at most two waits, each promoted or released at most once. Every genuine provisional promotion also uses a fresh target. These facts give termination and preserve the previous source invariants.

## 3. Cost and compatibility

Write $w$ for final waits, $p$ for permanent steps, $g$ for free permanent steps and $l$ for final provisional pairs. With the earlier notation the number of available sources is $\sum_i(N_i+s_i)-g-w$. A wait keeps its source base and has no original target purchase. Each isolated waiting displacement at a designated tip can lose its base-cover allowance. Its incoming leg is inactive, and an unpaid internal contact on its other leg would meet a listed blocked leg or another displacement, contradicting isolation on the joint temporary lists. External payments are independent of this omission.

At a promoted waiting step both issued sides are handled by $bT$ if necessary. Otherwise the original remaining leg suffices. In a special row the outgoing waiting reservations add to the old outgoing count, so retaining the row's bases still saves at least one against the preliminary estimate. An isolated waiting displacement loses no spoke allowance in this switch. For an active incoming leg at a flexible blocked receiver the unblocked active allowance persists as above.

The resulting upper bounds, with $D$ the number of blocked owners minus designations, $r$ the external cancellations, $k$ the live rows, $Z$ the isolated unresolved paired edges, $j$ the special rows and $m$ the ordinary matching total, are

$$
\begin{aligned}
C_{\mathrm{spoke}} &\le 2q-D+r+k+p+g+l+Z-j+w+\tau(J),\\
C_{\mathrm{base}} &\le 2q-D-r-p+g-l+2m-k-Z+j-w.
\end{aligned}
$$

Here the waiting charges cancel exactly. The base cover retains all bases. The comparison in $F$ keeps the native of each final waiting displacement. No matching in the permanent rows uses its isolated entry. That native uses no designation leg, since the unique blocked owner there is the receiver. Its base cannot be a dropped base, a reserved source base or a permanent-step base.

## 4. Enlarging the head graph

At a waiting receiver the reserved $cb$ already covers $cbT$. Only the alternate $abT$ can remain unpaid through the designated side. The pairing test is needed here. Other dirty alternates without issued protection still have the separate direct-payment rule. For each such unpaid $abT$ with $ab$ dropped, add $ac,cb$ to the dropped graph $H$.

The added edges are outside $H$. Receiver bases are distinct by target distinctness. Source bases are distinct by reservation. An idle receiver cannot be an active source. Both classes are free in the comparison because the blocked receiver's native is absent and the reserved source is blocked, permanently displaced or sponsored and supplies no permanent alternate. Thus all edges of $J$ are free together. A maximum triangle packing in $J$ gives $q-D+g+m+\nu(J)\le q$.

The cover conversion works for **every** minimum triangle cover of $J$. Keep the purchases for selected edges of $H$. For each selected extra edge buy its unique associated $bT$. Every triangle of $H$ is hit within $H$. The triangle $abc$ forces either retaining $ab$ or buying $bT$. A dropped base may occur in several obligations. Buying it once covers all of them. Additional triangles of $J$ need no separate conversion because they include at least one already retained base. The cost is at most $\tau(J)$. Summing Section 3 and applying the packing inequality proves the claim.

## 5. Boundary when the new pairing test is omitted

Take natives $abR,ahS,akP,cbD,ckE,bhT,acT,hfW,fgX$, ordinary labels $RS,RP,DE,WX$, matching labels $RD,SW,PE,XY$, and no other edges. The same argument works with an additional matching label $TZ$. All three ranks are nine in either graph.

All three hard contacts $bRD,hSW,kPE$ can be designated. The $a$ row contains $aRS,aRP$ and the $c$ row contains $cDE$. Requests for $aT,cT$ come from $abR,cbD$ through $aRP,cDE$. The contact $aRS$ is dirty for $ahT$ because $bhT$ is native. This is exactly the forbidden pairing. The other local tests hold. The $fWX$ contact has an unblocked payment and its row is inactive.

Applying the procedure without the safeguard drops $ab,ah,ak,bc,ck$. It pays $bT$ for the common requests. The dropped graph has no triangle and there are no waiting obligations. The resulting sixteen purchases miss exactly $ahT$. Restoring $ah$ gives a cover of size 17. This is an obstruction to deleting the test without another change to the procedure. It does not violate the stated theorem or Tuza's inequality.

## 6. Reproduction and stress cases

Use Python 3.13.5 with assertions enabled and the supplied directory structure. From this directory run the following commands. Expect empty differences.

~~~sh
python3 -B ../../packed.py | diff -u ../../packed.txt -
python3 -B orders.py | diff -u orders.txt -
python3 -B boundary.py | diff -u boundary.txt -
python3 -B regression.py | diff -u regression.txt -
~~~

The [supplied output](author.txt) reproduced. [The independent enumerator](orders.py) uses my previous graph primitives and edge-branching rank solver with the [fixtures](fixtures.py). It imports no proposed constructor. It checks all three ranks, the local hypotheses and the simplifying conditions for this finite family. In particular the eleven fixtures have only clean witnesses, all ordinary contacts internal and at most one provisional target. The enumerator explores all eligible designation orders, forced reservations, assignments, provisional matchings and minimum provisional payments. It chooses a minimum ordinary vertex cover and maximum ordinary matching by enumeration and tests every minimum cover of $J$ for the conversion. Equal intermediate states are memoized with multiplicity.

[The results](orders.txt) count 810,852 complete choices across the five new supplied fixtures and six additional graphs. The result columns give permanent steps, waiting steps, releases, active cases, provisional pairs, added obligations, triangles of $J$, packing number of $J$, comparison size, possible spoke-cover sizes and base-cover size. The separate [boundary checker](boundary.py) verifies the [failed variant](boundary.txt) in both exposure states.

* **double** requires two simultaneous waits at opposite ends of the same hard label. Both obligations survive and the comparison reaches rank 20.
* **compete** uses two labels competing for the same source. Only one remains reserved.
* **shared** has two obligations with the same dropped base $bc$. The triangles $abc,bcd$ have packing and cover numbers one.
* **two wait** promotes two waiting displacements together through $fTE$. **plus ordinary** promotes a waiting and a provisional displacement together through $fTG$.
* **bridge** has rank 22. The extra edge $ac$ and dropped edges $ak,ck$ make an additional triangle $ack$ alongside the obligations $abc,akm$. The comparison still reaches 22. The conversion checks every minimum cover of the enlarged graph.

[The regression driver](regression.py) invokes the proposed constructor separately, relabeling each graph twice in addition to its original names. It checks both final covers, the enlarged graph's packing and covering numbers, and the comparison packing against independently enumerated triangles. [All 1,548 runs](regression.txt) passed on 43 graphs, including special-row switches with packed waits, an unexposed packed receiver, and the earlier multi-step and external cancellation cases. These sampled runs and the finite enumeration complement the general argument.

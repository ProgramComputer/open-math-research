# Sending alternate requests to idle owners in a different row

Partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Independent agent-assisted review. No Lean or Rocq proof.

## 1. An orientation test

Apply [the result without paired-dependency restrictions](resolve.md) with its standing assumptions, including optional prescribed retirements. A potential request is specified by a triple $(a,b,T)$, where the owner of $ab$ has a clean internal witness at $a$ for $abT$. Exclude prescribed leaves as sources, but include optional leaves. The request usually goes to leg $aT$. We may instead send it to $bT$ under the rules below. In particular an alternate reaching an active opposite leg can sometimes leave that owner alone.

Fix a subset of potential requests to reverse. Each reversal must satisfy the following conditions.

* The leg $bT$ belongs to a native owner. At an exposed $T$ this owner is idle for internal ordinary contacts. At an unexposed $T$ it has no ordinary contact. Require $aT$ inactive for internal contacts.
* If $bhT$ is native and an internal contact pairs the owners of $ab,ah$, then the owner of $ah$ is a prescribed or optional leaf as in [Section 3 of the preceding result](resolve.md#3-which-leaves-can-still-act-as-sources).
* At a receiving owner of any reversal, all potential requests directed there, reversed or otherwise, go to the same leg.

Use test 1 from [the preceding result](resolve.md#1-statement) at every unexposed owner. Use its tests 2 and 3 on **the remaining straight requests**. In test 3 with equal incoming heads we only require the receiver to be internally idle if its tip is exposed. At an unexposed tip the original requirement of no ordinary contacts remains.

**Theorem 1.** Such a choice of reversals suffices for the existence of a subgraph $J\subseteq F[U]$ with

$$
2\tau(F+xU)\le4q+\tau(J)-2\nu(J).
$$

There are no path-length, row-orientation or multiplicity assumptions. In particular a step can now use a source in one row and the remaining leg of a blocked owner in another row.

For a fixed prescribed retirement choice this is a finite test with clauses of size at most two. Give each potential request one binary variable. Forbid an individually inadmissible reversal, and forbid the straight choice failing test 2. For two requests forbid the joint straight choice when test 3 fails. For each pair of choices sending requests to opposite legs of one receiver with at least one reversal, forbid those choices together. These are precisely the conditions above. Witness sets for an individual request are computed from the original graph. Choices do not delete any witnesses of a different request.

## 2. Assignment and coverage

Whenever an assigned witness first issues a clean request, direct it as specified, permanently. Its source, original witness and alternate are unchanged.

**Lemma 2.** The designation and payment rules of the preceding result apply with these directed requests, apart from the change to the bipartite steps explained in Section 3.

*Proof.* For a reversal the packed receiving leg was assumed. Its owner has no internal activity and no request on the other side. A blocked receiver of this kind is therefore an unsupported idle target, and the directed request can only be on the remaining leg. Indeed a designation of an idle owner requires an existing opposite request, which persists. A receiver of a reversal cannot be a flexible joint candidate because it cannot have requests on opposite legs. At unexposed owners the reversal purchases encounter no ordinary contact and cannot be canceled. Unblocked exposed receivers of reversals pay the directed leg, even in a special row, because a permanent displacement would require an internally active leg.

The tests for straight requests give exactly the old exchanges. At an exposed joint candidate ordinary contacts at an unexposed partner are harmless. All such contacts are covered by the unexposed payment procedure independently of purchases at exposed owners. This justifies the stated relaxation for joint candidates.

We check the role of a dirty pairing involving a reversed request. If the clean source $abR$ pairs with $ahS$ at $bhT$, that partner is a leaf by hypothesis. The clean source has a witness different from this pairing. At all stages where its request to $bT$ is issued, the prescribed leaf or optional leaf must keep its own base. In particular an optional leaf cannot have a uniquely assigned collision at its center in the presence of this other assignment. If the only assignment at the center is the collision itself, the direct-payment rule applies in the event of a drop. Thus no dropped alternate depends on the former leg $aT$.

The old leaf deduction for straight requests still applies. Its only additional potential request, in the proof of [Lemma 2 of the preceding result](resolve.md#2-all-dangerous-partners-are-leaves), is a request from the colliding partner $ahS$ at that same $T$. When this partner has a second internal witness and neither endpoint is a prescribed leaf, the request cannot have been reversed. Indeed its paired partner $abR$ has at least two internal contacts, so is not a leaf of either kind. The second reversal condition forbids this choice. Therefore all the tests used in that proof are on straight requests after all. This also proves that the old common-leg payments cannot acquire a new unprotected dependency.

At a straight request from a given alternate nothing has changed in its ordinary payment or mark rules. All later designations and changes of source status keep the same guarantees. $\square$

## 3. Allow steps across rows

Use all old steps. In addition, for an available source $abR$ active at $a$ with reversed alternate $abT$, allow a step to the idle owner of $bT$ if that owner is an unused eligible blocked target with remaining leg $bT$. The incoming leg is $aT$. It is inactive by the first reversal condition, and base uniqueness prevents its owner from being that of $bT$. At this exposed designated tip any owner of $aT$ is therefore unblocked. Apply the same simultaneous promotions and final bipartite matching to the enlarged options.

No new target requires a separate label argument. The target is idle, so the old permanent list entry has no retained ordinary edge. The new displacement leaves the opposite leg of the owner of $aT$ on the list, just as for the ordinary steps. The alternate still uses exactly the source base, the original remaining target leg and the inactive incoming leg. Thus the packing and assignment arguments do not use equality of the source row and target row. A permanent cross-row step also leaves every source's original active leg free, since it uses the source base at a different tip. The promoted displacement lies in the row of its **new** listed leg. The outgoing charge belongs to the row of the **source**. The total counts of both types are unchanged.

In the spoke cover a dropped source with a reversed alternate has its requested $bT$ paid by Lemma 2 if that owner is unblocked. Otherwise its remaining target leg is already paid by a permanent step or the new bipartite edge forces its right payment. Here a target of a reversal cannot be a waiting or active-incoming joint candidate. Retain every right payment of the final bipartite vertex cover, even in a special target row. A source may need it from a different row. The cover estimates already include the full vertex-cover size $l$. In particular there is no need to omit that payment in computing the one-unit saving of a special source row, which is obtained before the $l$ charges. No removed active payment can be a reversed request's designated leg, since such a receiver is idle. A reversed alternate also cannot rely solely on an active incoming payment in a different row, because its incoming leg $aT$ was required inactive.

Nothing changes in the base cover or the waiting correction. In the comparison a permanent alternate still uses a distinct free source base and the two target-tip legs described above. The estimates in [Section 5 of the preceding result](resolve.md#5-count) therefore apply without change. This proves Theorem 1. $\square$

## 4. Reproduction and scope

Use Python 3.10 or later, assertions enabled, with the [rank routine](../local/rebuild.py) in place. Run in this directory.

~~~sh
python3 -B route.py | diff -u route.txt -
~~~

An empty difference reproduces [the results](route.txt). The [constructor](route.py) verifies each chosen reversal and all remaining local tests, builds both covers and checks their incidence and simultaneous packing. The old cases exercise the empty reversal choice.

* Ranks 15 and 19 exhibit the old opposite active-leg failures with no prescribed retirement. Reversal alone suffices.
* At rank six use $abR,ahS,ajB,bjT,acT,chV$ with internal labels $RS,RB,TV$. The clean request from $abT$ faces the active $cT$. Its dirty partner $ajB$ has just one contact. The reversal to $bT$ is allowed.
* At rank nine use $abR,adS,akU,cbV,cdP,ckQ,acT,beT,dfT$ with internal labels $RS,RU,PV,PQ$. Opposite requests at $acT$ have different incoming heads $b,d$ with no disjoint witness choices. Reverse both $abT,cbT$ to the idle owner of $bT$. The remaining two opposite requests at $acT$ now have common incoming head $d$.
* At ranks 17, 19 and 20 the alternate $abT$ can be matched from row $a$ to the idle blocked owner $bjT$ with remaining leg $bT$. Its other leg $aT$ displaces $acT$. At rank 17 the step stays provisional. At ranks 19 and 20 the retained contact $cTV$ promotes it. The final case also has a paired dependency at the first receiver.

The remaining obstruction is the existence of the orientation. A free alternate leg may admit no reversal. An occupied one may have its own active or incompatible requested leg. In particular the result does not give unconditional matching transfer or establish Tuza's conjecture.

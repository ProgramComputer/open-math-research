# Testing the actual alternates instead of every exceptional edge

Partial strengthening for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. See the [independent agent-assisted review](paired-review/review.md). No Lean or Rocq coverage.

## 1. What must be controlled

Start with the [paired-support reduction](paired.md). We replace its exceptional-edge restriction by local tests. They allow a common end on two different labels even when the receiving tip has extra head neighbors or lies outside the matching. One new case actually permits two opposite requests on one owner. Both alternates then have a common third leg which one payment covers.

Retain the three rank equalities, the two-head native packing, and at most one leg in ordinary contacts for each exposed owner. Impose neither inherited exclusion from the original [path reduction](paths.md). Instead make the following definitions and tests. Each can be checked from the original packing before running any designation or assignment.

For an alternate $abT$ of $abR$, let $W(a,b,T)$ be the set of pairs $(h,RS)$ such that $aRS$ is internal ordinary with native partner $ahS$, and there is **no** native $bhT$. These are all clean witnesses at head $a$. They need not have been assigned. Say the alternate can request $aT$ if $W(a,b,T)$ is nonempty.

Make the following tests at each native $acT$, in both orders of its heads.

1. **External contacts.** If $T$ is unexposed, all ordinary contacts touching $acT$ can be covered by one edge, if any occur.
2. **One request and an opposite contact.** Suppose $abT$ can request $aT$ and $cTV$ is ordinary with partner $cdV$. Test this when $T$ is unexposed or $V$ is exposed. Require $d\ne b$ and some $(h,RS)\in W(a,b,T)$ with $h\ne d$. In the case where $T$ is unexposed, also require the following. If $abT$ has any internal witness $aRS'$ with partner $ah'S'$ and native $bh'T$, require $d\ne h'$.
3. **Two requests.** Suppose $abT$ can request $aT$ and $cdT$ can request $cT$ using clean witnesses on different labels. If $b\ne d$, require some $(h,RS)\in W(a,b,T)$ and $(k,PQ)\in W(c,d,T)$ with $RS\ne PQ$ and $b,h,d,k$ pairwise distinct. If $b=d$, require that $bT$ be free in the native packing, that $acT$ have no ordinary contact on either leg and that no hard matching contact touch this owner. A matching contact is hard when both legs are inactive for internal ordinary contacts.

The last requirement when $b=d$ can be weakened as described in Section 4.

**Theorem 1.** Under these tests the construction still gives a subgraph $H$ of the heads with

$$
2\tau(F+xU)\le4q+\tau(H)-2\nu(H).
$$

In particular this suffices in a counterexample minimal by edge count among all graphs. No orientation or row-size hypothesis is imposed.

These are sufficient tests. This theorem does not remove every restriction on the head graph.

## 2. The exchanges and common-leg payment

Use all assignments, both-endpoint supports and clean requests of [the paired procedure](paired.md#2-requests-that-do-not-need-a-paired-support-hypothesis). The distinction between assigned and unassigned witnesses is important. The **issued requests** use only assigned clean witnesses, so opposite requests always have different assigned labels. When a rank exchange is needed we may choose any clean witnesses for those same alternates. The exchange only changes a packing for the purpose of proving a contradiction. It does not change assignments or issue additional requests.

A request at $aT$ is packed by [exchange 2](../heads/REVIEW.md#2-rank-exchanges) with any clean witness. Test 2 supplies precisely the outside-head inequalities for exchange 3 on the opposite contact $cTV$. For the contacts tested in item 2, the alternative cases of that exchange show that the owner $dbT$ must occur and $cdV$ must have both legs in ordinary contacts. Thus $V$ is unexposed. A request at an exposed receiver cannot oppose an internally active leg. At an unexposed receiver, an opposite contact forces a unique requesting source. The owner at $cV$ gives $d$, the owner at $dT$ gives $b$, and the base $ab$ gives its unique owner. The extra clause in test 2 rules out an unexposed cancellation when another paired alternate relies on this request. Indeed if $bh'T$ were the colliding owner, the forced $dbT$ gives $d=h'$. This replaces exactly [Lemma 3 of the paired proof](paired.md#2-requests-that-do-not-need-a-paired-support-hypothesis).

For two opposite issued requests with $b\ne d$, test 3 supplies witnesses for [exchange 4](../heads/REVIEW.md#2-rank-exchanges). The outside heads are distinct and cleanness excludes both paired conflicts. This exchange increases the rank with spokes and is impossible.

Consequently if both legs of $acT$ receive requests they all have the same other head $b$. Indeed any request from one side must agree with any request from the other side. The only two alternates giving these requests are $abT$ and $cbT$. Pay $bT$ once from the allowance of $acT$. This owner was never blocked. It has no ordinary contacts and could not be blocked by a hard matching contact. It cannot be permanently displaced since every permanent displacement has an active leg. Its spoke allowance remains available even in a special-row switch. At an unexposed owner the joint payment needs no cancellation, since the owner has no ordinary contacts. The base cover requires no request payments. If a provisional step displaces this owner the base allowance can still be omitted.

The common payment cannot leave an unprotected third alternate. In [the paired proof](paired.md#2-requests-that-do-not-need-a-paired-support-hypothesis) an alternate without its own clean request can rely on a partner's clean request only in the presence of an owner $bh'T$. Here $bT$ was required free. Thus paying the common leg instead of $aT,cT$ covers exactly the alternates that need those requests.

Finally test 1 gives the initial unexposed payments when there is no request. The cancellation of a missed ordinary contact at a requested owner uses test 2 in each direction and the uniqueness argument above. The second partner is unexposed and has both legs active in ordinary contacts. If it had no request, its original payment would have covered the contact. The reverse exchange gives the same two-leg conclusion at the first owner. Test 1 therefore forces every contact on either owner to use the shared label. This is the cancellation and mark count used in the path proof.

These checks restore the assignment and payment conclusions needed in [Sections 3–6 of the paired proof](paired.md#3-extra-available-sources). No other part of those sections uses the exceptional-edge restriction. Theorem 1 follows. $\square$

## 3. Comparison with the inherited exclusion

The exceptional-edge restriction in the paired proof implies all three tests. At an unexposed owner opposite contacts with different labels would have partners with distinct outside heads, since a shared head would force the owner to be exposed. The two contacts and two partner spokes would then replace three native owners, increasing the rank. Thus test 1 follows. In test 2 the label $TV$ differs from every internal witness label of the source since none meets $T$. A shared outside head would force $acT$ to have only $a,c$ as head neighbors at its tip. But $bT$ exists. The same reasoning with the witnesses of two requests gives test 3. This also shows why the cases of equal incoming heads in Section 2 go beyond the previous restriction.

For a simple sufficient multiplicity criterion, suppose every native owner has at most one leg in any ordinary contact and every leg in an internal contact has at least five internal witnesses. Suppose also that whenever $abT,cbT$ admit opposite requests at $acT$ on different labels, $bT$ is free and $acT$ is in no hard matching contact. Then all three tests hold.

Indeed at most one internal witness can be unclean for a fixed alternate. The owner of $bT$, if present, determines the only forbidden partner head. A partner head determines its unique native base and hence the label. Thus any nonempty $W$ has at least four choices. In test 2, $d=b$ would make $bTV$ another ordinary contact on the other leg of $cdV$. Any forbidden $d=h'$ in the extra clause would give the same contradiction, since $h'T$ is then present. We can avoid $h=d$. This also shows that receivers of opposite requests have no ordinary contacts, since if $T$ is exposed and $V$ is unexposed the same exchange would force a two-leg owner, excluded here even at $V$. For test 3 with $b\ne d$, first choose $h\ne d$. Among choices for $k$ exclude the two heads $b,h$ and one label $RS$. At most three witnesses were discarded, so one remains. Test 1 is immediate under the global one-leg assumption.

## 4. A modest relaxation of the common-leg test

It suffices in test 3 with $b=d$ that every hard matching contact touching $acT$ have at its other leg an idle exposed owner with **no possible request at either leg**. Keep the requirement that $bT$ be free and that $acT$ have no ordinary contact. The idle owner on the other end never receives a request and so no such contact can be designated. At final payment a missed hard contact of this type has an allowance from that other idle owner to buy the label. Distinct labels still use distinct idle owners. No other issue arises at the common-leg owner.

## 5. Examples and reproduction

Use Python 3.10 or later with assertions enabled and [the rank routine](../local/rebuild.py). Run from this directory.

~~~sh
python3 -B witnesses.py | diff -u witnesses.txt -
~~~

An empty difference reproduces the [recorded output](witnesses.txt). The [checker](witnesses.py) extends the [paired checks](paired.py). It computes the potential clean witnesses before choosing assigned contacts, tests the conditions above, verifies the three ranks, and checks both covers and the simultaneous comparison for twelve seeded orders per graph.

Take native triangles $abR,ahP,bcS,ckQ,acT,ghW,gkV$, ordinary labels $RP,SQ,WV$, matching labels $RS,PW,QV$ and extra leg $bT$. Both $a\to b$ and $c\to b$ occur with distinct labels. The owner $acT$ is unexposed and has the extra neighbor $b$. Both $abT$ and $cbT$ request legs there. The leg $bT$ alone covers both. All three ranks are seven. The construction drops six bases and reaches two covers of size fourteen. Adding a matching label $TU$ exposes $acT$ without changing the ranks. Adding the owner $ayU$ as well tests the hard label in Section 4 and gives rank eight. All three graphs violate the inherited exceptional-edge restriction.

The exceptional-edge restriction is only partially removed. In particular, a clean request facing a forced common partner on the opposite active leg and opposite requests requiring different incoming heads with no disjoint witness choices are still obstructions to these exchanges.

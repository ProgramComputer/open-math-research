# Independent review of the deferred hard-contact designation

Agent-assisted review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. This review concerns [joint.md](../../joint.md), using [witnesses.md](../../witnesses.md), [paired.md](../../paired.md) and the [previous review](../review.md). The earlier report is unchanged.

**Verdict.** The new rule passes. It removes the hard-matching-contact condition at a joint candidate, including the idle-partner condition from the earlier relaxation. I found no gap in the conditional inequality. The rank-nine example defeats the former rule with that hypothesis deleted. It satisfies the new rule. This result leaves unrestricted matching transfer and Tuza's conjecture open. No Lean or Rocq verification.

## 1. Exact scope

Take finite simple $F$, heads $U$, a matching $M$ off $U$ and a fresh vertex $x$ adjacent exactly to $U$. The packing and cover use edges. Require

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and a packing of $q$ two-head triangles in $F-M$. At every owner exposed by $M$ at most one leg can occur in any ordinary contact. Only internal ordinary contacts, where both tips are exposed, count for assignment and activity. Retain witness tests 1 and 2 in their original ranges and test 3 for different incoming heads. In test 3 with equal incoming head $b$, retain freeness of $bT$ and absence of ordinary contacts on both legs of $acT$. Only the condition on matching contacts disappears. The claimed conclusion is existence of $H\subseteq F[U]$ satisfying

$$
2\tau(F+xU)\le 4q+\tau(H)-2\nu(H).
$$

This check uses the three source categories of the paired construction. It makes no claim about combining the change with separate proposals to retire sources.

## 2. Mathematical checks

**Potential versus issued requests.** Two opposite issued requests use assigned contacts at different heads and therefore different labels. Test 3 and the rank exchange exclude different incoming heads on those two requests. If both legs ever receive requests, comparison with a request on the other side forces every present or future source on a given side to share one incoming head $b$. Base uniqueness gives one source per side. Freeness of $bT$ follows from test 3. Conversely, two distinct issued sources on one side, or even one issued source with a packed incoming leg, make any future opposite request impossible. This proves irreversibility of the fixed status. It also shows why the designation must use the status at the time of the decision.

With $bT$ free, the request on $aT$ from $abR$ cannot be the payment guarantee for a distinct unclean alternate relying on a clean partner. That would require a colliding native owner containing $bT$. Consequently an unavailable source of such a request may be ignored at the final payment. Every dropped base is from a final available source. If a flexible owner later becomes fixed, this shortcut is no longer used there.

**Taking a step immediately.** An eligible flexible endpoint $aT$ of a hard designation has an opposite issued request at $cT$ from an available owner of $cb$. The alternate $cbT$ uses a released source base, the new blocked owner's remaining leg and the free $bT$. All earlier target tips lie on other matching labels. The new target is idle without ordinary contacts, hence unsupported, and deleting its new list entry cannot lose a row edge. An immediate step does not require the prior designation of the target in a separate round.

If the other endpoint $aY$ also forces a step, its owner $adY$ has $d\ne c$ by uniqueness of $ac$. Equality of the source bases would require one exposed owner of $cd$ to issue from both its legs. The one-leg hypothesis forbids that. Distinct matching labels at later stages cannot reuse a source taken now, since it leaves availability. Earlier source categories persist, including conversion of an unlisted sponsor to a listed owner. A newly eligible source must be taken into account before the next designation test. These properties also prevent a repeated forced step when two labels require the same source.

**Cover and packing compatibility.** The target's original remaining leg $cT$ is bought if $aT$ never receives a request. This covers all one-sided requests even if the owner becomes fixed after the designation. If $aT$ does receive a request, persistence gives the common free incoming leg $bT$ for both sides. Buy it from the same one-unit reserve. All matching contacts there are covered by the designated label, and there is no ordinary contact. This target never reappears on the provisional side. A special-row change cannot withdraw its reserve. The purchase is a cover choice independent of the simultaneous use of $bT$ in the comparison packing.

At a final unblocked exposed flexible owner only requests from available sources can matter. Two such sides require the common leg, one side requires just its own leg, and no such side leaves the allowance unused. If a hard contact at $aT$ is still missed, either a request from an available opposite source gives eligibility or there is no available request on either side. Indeed in the latter case a sole available request at $aT$ would have paid that leg. For any other endpoint the original exhaustion test still gives eligibility or an unused idle allowance. A wholly eligible hard contact on an undesignated label contradicts closure. Thus a missed label has a spare allowance. Different labels have disjoint tips. The base cover can use an idle owner at every remaining hard label, since a hard contact with no idle endpoint would remain eligible. Displaced allowances are omitted only on designated labels. No permanent displacement can be an idle joint candidate.

All additional steps are free. Each contributes one to $p$ and $g$, requires one source and no displaced owner, and uses the existing permanent-target payment. They cannot consume sponsoring contacts or row matching edges. The forced source's base stays out of $H$. The same count of available sources as in the paired proof is therefore valid. In the notation of that proof the comparison has size $q-D+g+m+\nu(H)$ and the cover sum is at most $4q-2D+2g+2m+\tau(H)$. The rank of $F$ gives the claimed conclusion.

## 3. Boundary and new stress cases

* In the [earlier rank-nine example](../review.md#5-wording-and-boundary-checks), after $kQV$ alone the $c$ row is not live. The old second designation $aTU$ is forbidden. When $bRS$ also blocks the source of $bc$, the contact $cSQ$ makes that row live. The $aRP$ assignment is also present. Designating $aTU$ now forces $bcT$ and reserves $bT$. All eight eligible orders end with $D=4$, $m=k=3$ and $p=g=1$. The comparison can use $bRS,hPW,kQV,aTU,yzJ,bcT,aRP,cSQ,gWV$. Its nine triangles have disjoint edges. The two covers cost 19 and 17.
* In **two-dual**, my rank-18 example, $aTU$ forces $cbT$ and $mkU$ together. The two active sources cannot be identified. Both legs at each candidate already have issued requests. The comparison reaches 18 and the covers cost 36 and 34. Simply joining two copies of the small rank-seven example at a common head and adding the same hard label would instead give rank 15 in $F$ for 14 natives. The extra component in this fixture ensures the required rank equality.
* In **becomes-fixed** and **packed-second**, one possible initial sequence is $bRZ,lAC,mBD,cTU,dPX$. The immediate step uses $abT$ when $aT$ only has the request from $abR$. The new request from $adP$ on $aT$ fixes the owner. In the second graph $dT$ is packed by $diT$. The reserve must still buy $aT$. Other sequences in the same graphs permit an ordinary designation with no immediate step.
* In **compete** and **compete-live**, the hard contacts $aTU$ and $dLM$ both depend on the source $bcS$. Either can be chosen first, but only one can consume the source. In the smaller fixture, if $bcT$ is selected, the other candidate can ignore both its issued requests because one source is used and the other is outside a live row. It can then buy the missed label.
* In **switch-a** and **switch-c** the new forced step occurs alongside an unresolved paired edge, a sponsored owner and a special-row change. The rank is 19 in both graphs. For **switch-c**, $a$ switches while $bc$ drops in row $c$. The $bT$ payment survives. The sponsoring contact and isolated row contact both enter the comparison.

Two clarifications would improve the prose. In Section 2 the common head is forced for each opposing pair witnessed on different labels. A candidate can also have a different potential incoming head on the same label as a potential opposite request, as in **packed-second** with $aPQ$ and $cPQ$. In Section 3 the source category persists, but an immediate step removes its source from the available set. The actual rules and checker use both distinctions.

## 4. Reproduction and limits

Use Python 3.13.5 with assertions enabled and the supplied directory structure. From this directory run the following commands. Expect empty differences.

~~~sh
python3 -B ../../joint.py | diff -u ../../joint.txt -
python3 -B enumerate_orders.py | diff -u orders.txt -
python3 -B regression.py | diff -u regression.txt -
~~~

[The author's output](author.txt) reproduced. [The independent enumerator](enumerate_orders.py) imports only the graph primitives and previous independent edge-branching rank solver from [audit.py](../audit.py). It recomputes the three ranks, checks that all ordinary contacts in its eight fixtures are internal and clean, and tests every opposing pair on distinct labels. It exhausts eligible designation orders, label choices, maximum provisional matching choices and minimum bipartite payments on those graphs. It checks the simplifying restrictions it uses, including at most one provisional target and no nonfree permanent displacements. It selects a minimum ordinary row cover and a maximum row matching by enumerating subsets. It then tests both covers against all triangles, checks the packing by edge incidence and recomputes the cost bounds.

[The enumeration](orders.txt) reached 1,710 memoized states and 76,602 complete choices. Each result row lists immediate single-sided or dual-sided steps as S or D, promoted free steps as P, or a dash when there are no permanent steps. Next come the number of later fixed immediate targets, ignored request legs, provisional pairs, comparison size and the two cover sizes. The final number counts choices producing that result.

[The regression driver](regression.py) separately reuses the author's construction and [the earlier output inspector](../stress.py). It verifies the final objects for 31 graphs, each under three renamings and twelve seeded orders. [All 1,116 runs](regression.txt) passed. This second check samples choices. The mathematical argument in Section 2 establishes the extension.

## Response

Section 2 now limits the common-head assertion to requests using different labels. Section 3 distinguishes persistence of the source category from availability after the source supplies a permanent step.

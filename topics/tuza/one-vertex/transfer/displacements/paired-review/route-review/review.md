# Independent review of the routing criterion and the simultaneous obstruction

29 December 2026 UTC. Agent-assisted review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343) of [the orientation theorem](../../route.md), [the rank-17 boundary](../../route-boundary.md) and both constructors. The [input digests](inputs.sha256) specify the files checked. I used [the retirement and paired-dependency review](../retirement-review/review.md) for the unchanged comparison, protection and waiting arguments.

**Verdict.** Both claims pass. The orientation constraints have a binary clause formulation for fixed prescribed leaves. A right payment at a special target row can be essential. The rank-17 example obstructs even the simultaneous orientation of the requests actually needed by the displayed procedure. It still admits the stated cover repair. This is a conditional transfer result and an obstruction to one method. Tuza's conjecture remains open. No Lean or Rocq verification.

## 1. Scope and orientation

Take a finite simple graph $F$, heads $U$, a matching $M$ outside $U$, and a fresh vertex $x$ adjacent just to $U$. Require

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and a packing of $q$ triangles in $F-M$, each with two heads. Packing and covering use edges. Retain the one-leg condition at each exposed native for **all** ordinary contacts. Activity itself counts only internal ordinary contacts. Prescribed leaves and their necessary starters satisfy [the retirement rules](../../retirement.md#1-purpose-and-statement). The ordinary contact cover test at unexposed receivers still applies.

For each clean potential request $(a,b,T)$ outside prescribed sources, its possible target legs are $aT$ and $bT$. The witness set depends only on the fixed graph and prescribed sources. A variable chooses the leg once for this alternate, independently of how many assigned contacts later justify the request. In particular an optional leaf remains a possible requester.

The static conditions give forbidden conjunctions of size at most two.

* The straight choice fails if the opposite-contact test fails. A reversal fails if its new leg lacks an owner, that owner has forbidden activity, the original leg is internally active, or the relevant dirty partner is not a prescribed or optional leaf.
* A pair of straight choices fails if it violates the opposite-request test. In the equal-incoming case an exposed joint candidate must be internally idle. At an unexposed tip it must have no ordinary contact.
* A pair sending to opposite legs of the same owner fails whenever it contains a reversal. If a receiving owner of a reversal had requests on both legs, one of those requests would oppose that reversal. This captures even conflicts between a reversal and a pair of straight requests.

Negating each forbidden conjunction gives one clause. The argument does not assert a binary encoding of the choice of prescribed leaves. The independent [orientation checker](orient.py) compares the clauses with explicit grouping of all requests by destination under every assignment in the finite tests below.

## 2. Payments, displacements and comparison

A reversed request goes to a packed leg of an internally idle owner with no possible request to the opposite side. An idle blocked owner must already have had a persistent request on the side opposite the designation. Thus the directed leg is the remaining leg. Such a receiver cannot be a joint candidate. At an unexposed receiver a reversal encounters no ordinary contact, so no cancellation can remove its payment. At an exposed unblocked owner a permanent displacement would have needed an incident retained row edge. Internal idleness precludes that displacement and its special-row omission.

A straight joint receiver with an external ordinary contact causes no extra charge. The unexposed procedure covers that contact independently. In fact a missed contact at an unexposed end could only arise from a straight request. The opposite-contact test and exchange force its partner to have both legs in ordinary contacts and hence to be unexposed. Consequently no missed contact requires a contribution from an exposed joint candidate.

The dirty-partner check must be applied before reversing a request. If $abR$ pairs with $ahS$ at native $bhT$, sending a clean request on $abT$ to $bT$ leaves $ahT$ unpaid by that purchase. The second reversal rule keeps the partner's base whenever the reversed request is issued. A distinct assignment at the center is necessary for the clean request, which prevents restoration through this collision. When the collision alone is assigned the old direct charge suffices. In the straight proof of the analogous leaf deduction an additional potential request by $ahS$ cannot be reversed. Its partner $abR$ already has two contacts and therefore fails the leaf condition. Both applications of the earlier deduction still use straight requests.

For a new step from $abR$ to the owner of $bT$, the incoming leg $aT$ is inactive. Its owner differs from the target by base uniqueness. The sole blocked owner at the tip is the target. Thus the incoming leg is free or released by an unblocked displacement. In fact a clean witness already forces $aT$ packed by the original exchange. The target's old list entry is idle, and the replacement is processed with the same simultaneous trial as all other waiting and provisional entries. The selection and assignment rules only use one entry per tip, persistence of guards and an inactive incoming leg. Row equality of source and target is unnecessary. A newly permanent source still uses its base at a different tip, freeing its own listed leg. Outgoing steps are charged at the source, and the displaced vertex is counted in the row of its surviving leg.

In the spoke cover the permanent target payment persists. At an unused blocked receiver every available reversed source has the required bipartite edge. A dropped source cannot be the paid left endpoint, so the right payment must survive even when the target row switches. All right payments fit in the original provisional matching charge. The special-row saving was computed before that charge. An omitted active payment cannot be the reversed receiving leg or its required inactive incoming leg. The base cover loses no additional contact. The simultaneous packing therefore still has size $q-D+g+m+\nu(J)$ with the previous counting conventions. Summing the covers and applying its rank bound gives

$$
2\tau(F+xU)\le4q+\tau(J)-2\nu(J)
$$

for the constructed $J\subseteq F[U]$.

## 3. Rank-17 boundary

I rebuilt [the given input](../../route-boundary.md#1-instance) from its native triangles and two lists of labels. The [independent audit](obstruction.py) checks all three ranks, ordinary incidence, labels, owners and steps. The ten ordinary labels have unique contacts. Every hard matching contact has active opposite legs. All requests, however oriented, are at $T$, away from $bRX,dDY,hSK$. Thus all six designation orders are possible.

The four singleton pairs on contacts $fTV,gTW,rXA,tYB$ give three choices each, since both endpoints cannot be prescribed. The four remaining singletons $adP,cbQ,alA,cmB$ each admit two choices. The two dirty pairs have private starters at their centers. This gives $3^4 2^4=1296$ valid choices. All 7,776 histories leave the same two retained edges $aRS,cDK$. The four live blocked owners each have two assignments, no reservation or isolated unresolved pair removes either row edge, and no eligible target, cancellation or special switch can keep any of their four bases. Both clean requests therefore issue from dropped sources.

With $u,v$ denoting reversal of $abT,cdT$ respectively, the clauses are $u$, $v$ and $\neg u\lor\neg v$. Indeed the straight choices each face a single clean outside partner $h$ equal to the opposite contact's partner. The prescribed and optional leaf rule permits reversing either individually. Together they require different legs of the idle native $bdT$. The dropped graph is triangle-free. The comparison packing has size 16 and the base cover has size 32. The 32 initial spoke purchases miss exactly $abT,cdT$. These two triangles share no edge. There are nine ways to add two edges, including $bT,dT$, and no way to add just one. These counts concern extending this purchase set. They do not imply a lower bound of 34 for the graph's cover number.

I also checked the distinct-head exchange. The twelve new triangles have 36 different edges using only the eleven removed natives, four ordinary labels and spokes. Identifying the outside heads repeats exactly $xh$. This verifies why that exchange does not contradict the actual example.

## 4. Further finite checks

The [comparison script](compare.py) imports no supplied constructor. It reconstructs every proposed routed graph and [four further inputs](examples.py). For these fixtures it checks the simplifying conditions of private internal labels, no waiting or sponsorship and at most one eligible target. It enumerates designation orders by caching equal states, considers every final choice of provisional source and minimum bipartite payment, and constructs ordinary matchings and covers by finite search. It checks the actual incidence of all triangles against the two purchases and the simultaneous packing. Each dropped graph here is triangle-free. The [comparison output](compare.txt) gives the rank, number of orders, number of step choices and tuples of promotion indicator, packing size, spoke size and base size. The seven proposed routed cases agree with the recorded sizes.

* At rank five a reversed request reaches an unexposed idle owner. The straight receiver has an external ordinary contact.
* At rank nine a joint candidate has an external contact on $aT$. The unexposed partner covers it, independently of the joint payment.
* At rank 18 prescribe $bqW$. The only retained edge in row $b$ is its protected contact with $boO$, so that row switches. The two sources $abR,ebH$ reverse to $bT$ at the blocked owner $bjT$. Either cross-row step stays provisional. The only minimum bipartite cover is the target. Deleting its payment misses exactly $abT,ebT$. The spoke cost is 35. The base cost is 33 or 34 depending on the displaced owner.
* At rank 15 two reversals to $bT$ coexist with opposite straight requests on $acT$ with common incoming head $d$. Either provisional choice displaces this joint owner. Its two straight sources are unavailable. The resulting comparison has size 14 and the cover sizes are 28 and 27.

The [orientation output](orient.txt) gives the rank, raw request count, valid prescribed sets, sets with a solution, direction assignments tested and assignments passing. The direct and clause checks agree on 28,037 assignments across 8,608 graph and prescribed-set combinations. These finite checks supplement the argument.

## 5. Reproduction

Use Python 3.13.5 with assertions enabled. Keep the sibling directories for the original rank routine and the independent [graph routines](../audit.py), [hypothesis helper](../retirement-review/hypotheses.py), [fixtures](../retirement-review/cases.py) and [matching routines](../joint-review/enumerate_orders.py). No third-party Python modules are needed. Run here. Expect matching digests and empty differences.

~~~sh
shasum -a 256 -c inputs.sha256
python3 -B ../../route.py | diff -u ../../route.txt -
python3 -B ../../route-boundary.py | diff -u ../../route-boundary.txt -
python3 -B orient.py | diff -u orient.txt -
python3 -B compare.py | diff -u compare.txt -
python3 -B obstruction.py | diff -u obstruction.txt -
~~~

The supplied [routing](../../route.txt) and [boundary](../../route-boundary.txt) outputs reproduced byte for byte. The independent [obstruction output](obstruction.txt) records the additional checks.

**Integration note.** The coordinator adapted the paths for the research branch, standardized Markdown and regenerated the input digests for these files. The source question is linked at its original repository. The shared-label result now explicitly imposes the qualification from its review.

# Independent review of paired supports and local witness tests

29 December 2026 UTC. Agent-assisted mathematical review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [paired.md](../paired.md) and [witnesses.md](../witnesses.md) against [paths.md](../paths.md), the [rank exchanges](../../heads/REVIEW.md#2-rank-exchanges), the [exceptional-tip observation](../../heads/matching.md#2-local-conclusions-and-dropped-triangles) and the [designation and external payment rules](../../local/local.md).

**Verdict.** Both conditional reductions pass, including the multiplicity criterion and relaxed hard-contact test. I found no gap in the claimed inequalities. Two wording clarifications follow below. No Lean or Rocq verification. Neither reduction settles unrestricted matching transfer or Tuza's conjecture.

## 1. Scope and common ingredients

For a finite simple graph $F$, choose heads $U$, a matching $M$ off the heads and a fresh vertex $x$ joined precisely to $U$. Triangle packing means edge-disjoint triangles. A cover uses edges. Require

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and a fixed packing of $q$ triangles in $F-M$ with exactly two heads each. At each owner whose tip is incident with $M$, at most one leg may occur in any ordinary contact, including one with an unexposed tip. Only ordinary contacts between exposed tips count for activity and assignment.

The paired result retains item 1 of the path statement, concerning distinct-label arrows into the same head. The witness result replaces this item by all three local tests in both head orders, using either the original or the relaxed hard-contact provision. Neither requires item 2 of the path statement. The conclusion is existence of $H\subseteq F[U]$ with

$$
2\tau(F+xU)\le 4q+\tau(H)-2\nu(H).
$$

In an edge-minimal counterexample among all graphs $H$ would have fewer edges as soon as $U$ is nonempty. With $U$ empty the hypotheses leave no triangles. The reduction itself needs no assumption that Tuza's inequality holds for $H$.

An unused head edge would augment the fixed packing via $x$. An exterior triangle or contact with both legs free augments it in $F$. If an ordinary contact has only one packed leg, moving the owner to its spoke releases that leg and permits the contact too. Thus all head edges have native owners and both ordinary legs have owners.

## 2. Clean requests and possible collisions

For the request from $abR$ through $aRS$ with partner $ahS$, the alternate tip $T$ differs from $R$ by definition and from $S$ because otherwise $bRS$ would violate the one-leg condition at $abR$. If the witness is clean, an owner of $bT$ does not use $h$ and cannot use $a$ by base uniqueness. Exchange 2 therefore gives packedness of $aT$. In exchange 3 the only remaining obstruction to moving that owner to its spoke is a shared head $d$ with the partner $cdV$ of the opposite contact. In exchange 4 the two clean witnesses exclude $bhT,dkT$. The crossed conflicts $bkT,dhT$ are resolved by the listed alternative spoke replacements. Either replacement uses just its own obstructing owner even if both conflicts occur. The source and partner heads in each exchange avoid the two receiving heads by uniqueness of the base $ac$. The two ordinary labels needed together are distinct. These checks permit choosing a different witness for each exchange.

Under the paired hypothesis the distinct-label rule supplies the outside-head inequalities at every use. A receiving tip already sees the third head $b$, and an unexposed owner cannot be exceptional. Supports at both endpoints of an assigned contact preserve the unique assigned head on each label. Thus opposite issued requests would need distinct witness labels and violate exchange 4.

For the assigned collision $abR,ahS,bhT$, a second assigned contact at one endpoint has a different partner head, since each head pair has only one native base. Its request at $aT$ is clean. If cancellation were possible at an unexposed receiver, exchange 3 would force $dbT$ for the opposite partner $cdV$, hence $d=h$ for a request from $abR$. The distinct-label rule excludes this since $TV$ contains $T$ and $RS$ does not. The other endpoint works with $b,h$ interchanged. A dropped source relying on its partner's request still has its **own** bipartite edge when needed, because the matching rule includes every eligible alternate.

## 3. Lists, sponsorship and the two covers

An assignment initially involves a blocked endpoint, or later joins two displacements. A supported blocked endpoint cannot be an unsupported target. Before any step, an unsupported blocked owner has already lost the assignment on every relevant label at that owner. Its status persists. Two unsupported blocked tips cannot have a contact touching either blocked owner. A contact between two remaining blocked legs must be the assignment, since at either tip the unique blocked owner has only one active leg.

These facts ensure isolation of each removed target entry and persistence of all old row edges. A new edge at a displacement and a remaining blocked leg already has its assignment at the blocked end. An edge between displacements can be assigned at promotion. There is only one entry per tip, so these assignments are compatible even in simultaneous promotions. The same blocked-end argument works for later designations adjacent to old displacements.

Each unresolved assigned collision in a live row has at least one listed endpoint. With precisely one, this endpoint must be blocked. All internal labels meeting it were processed before sponsorship. It stays supported and cannot gain a later extra assignment at a displacement. Its only assigned edge leads to the unlisted sponsor, so it stays isolated until that sponsor enters the lists. Final sponsors thus have distinct sponsoring contacts, disjoint endpoint owners and no competing ordinary match on those labels. A provisional displacement of a final sponsor would list its active leg beside the sponsoring partner, forcing promotion. Sponsorship may persist after a second assignment at the unlisted end, with the unused direct charge still allowed.

When a sponsor changes category its unique active head remains fixed. Every permanent source remains a blocked supported owner, displacement or sponsor in its original live row. The owner appears in only one category and has at most one outgoing step. Counting permanent targets gives $p-g$ displacements, so the stated sum of available counts is $\sum_i(N_i+s_i)-g$ even with a cycle. The sponsor charges cancel in this sum.

Doubly listed unresolved contacts are isolated edges, since every incident row edge is assigned. On the remaining nonempty triangle-free graph the endpoints of a maximum matching cover all edges. At least one endpoint of a matched pair lacks an unmatched neighbor, since two such neighbors give a triangle or an augmentation. Omitting that endpoint saves one. Removing the isolated components first therefore gives $\sum b_i\le 2m-k-Z+j$.

For a special row the old contribution, ignoring nonnegative mark and provisional charges, is $1+z_i-P_i+o_i$. Keeping the bases and using the row vertex cover instead costs $z_i-P_i$. Other rows keep their required payments. In particular, at a permanent displacement the tip is designated. Any opposite active leg removed there cannot be needed by a dropped alternate from another row. The alternate's required leg is then either the paid remaining target leg or belongs to another unblocked owner at this tip. A second displacement there is impossible. At an unused unsupported target the opposite active leg belongs to an unblocked owner whose allowance remains, and the bipartite cover handles the inactive case. External and common-leg payments persist. At switched blocked legs the same argument uses uniqueness of the blocked owner. Contacts with two unpaid legs have both entries listed and are covered by their own row. A removed target entry cannot contact a blocked or displaced unpaid partner by the unsupported-tip facts. This verifies simultaneous row changes.

In the base cover every base stays, and the omitted displacement allowances are at designated tips, distinct from sponsors and from external savings. In the comparison packing, deleting the blocked owners, permanent displacements and final sponsors releases all permanent source bases. Each permanent alternate uses its own target tip, with its incoming leg inactive. A sponsoring contact uses two active legs. Neither is a target leg or a designation. Its blocked endpoint is isolated and its other leg unlisted. Thus the row matchings fit alongside all the sponsoring contacts and alternates. Every dropped base is available and has no outgoing permanent step. A packing of $H$ fits too. The size is $q-D+g+m+\nu(H)$ even if permanent steps cycle. The cover bounds sum to $4q-2D+2g+2m+\tau(H)$ before applying the rank bound. This proves the stated inequality.

## 4. Local witness replacement

A rank contradiction can use any clean witnesses with the tested inequalities. Assignments only decide which requests are actually issued. Test 2 supplies the distinct outside heads for exchange 3 in the tested cases. That exchange forces $dbT$ and then $dTV$, making $V$ unexposed. At an unexposed receiver the source is unique since $cV$ determines $d$, $dT$ determines $b$ and $ab$ determines the source. The additional clause rules out a paired collision relying on a cancelled request. A missed contact forces the same exchange in reverse. Each endpoint now has contacts on both legs. Test 1 forces all those contacts onto their one shared label. Each endpoint misses at most one contact. Substituting the label saves one allowance in each cover and marks at most two sources per miss.

Opposite issued requests have different assigned labels. Test 3 and exchange 4 exclude unequal incoming heads. Hence every request on either side must have the same other head $b$, and the only relevant alternates are $abT,cbT$. A paired collision needing one of these requests as a substitute would have to pack $bT$, contrary to freeness. The common-leg purchase survives all row changes since its owner has no active leg and cannot be a permanent displacement. Under the relaxed rule the opposite idle owner of each hard contact can never receive a request. This prevents that designation even before the second request arrives. An uncovered hard label then uses that idle allowance. Distinct labels use distinct owners. A provisional displacement can omit the common owner's base allowance since that cover keeps all bases.

The inherited distinct-label restriction implies test 1 by the two-contact exchange at an unexposed owner. It implies the head inequalities of tests 2 and 3 since an alternate contributes the third neighbor at $T$. The multiplicity criterion also checks out. One unclean witness at most leaves at least four choices per nonempty clean set. After avoiding $d$ at the first choice, the other choice must avoid only two heads and one label, each costing at most one witness. The global one-leg restriction in this criterion excludes $d=b$ or $d=h'$ by a second ordinary contact at $cdV$. Under this stronger restriction the argument works even for unexposed $V$.

## 5. Wording and boundary checks

* In witnesses.md Section 2 insert “For the contacts tested in item 2” before the assertion that $dbT$ must occur. The general tests skip exposed $T$ with unexposed $V$. This distinction is needed. In the case called **limited**, take $abR,ahS,acT,chV,bjT$, ordinary labels $RS,TV$, matching labels $RP,SQ,TU$ and extra leg $bP$. The ranks are five. The designation $bRP$ issues $aT$ via $aRS$. The opposite contact $cTV$ has $d=h$, yet the owner is $bjT$, and $chV$ has only one leg in ordinary contacts. Its external allowance covers $cTV$. The proof uses the narrower statement throughout.
* The last paragraph of witnesses.md should refer to the **exceptional-edge restriction** by name. In paths.md this is item 1. Item 2 there is the paired-support exclusion, which paired.md fully removes.
* The case called **boundary** shows why simply deleting the hard-contact check would break this procedure. Add $yzJ$, ordinary $UJ$ and matching $JF$ to the rank-eight idle-partner example. Now $ayU$ has active leg $yU$. The ranks are nine. First designate $kQV$, issuing $cT$. Then $aTU$ is eligible. Designate it and next $hPW$, issuing $aT$ on the already designated leg. This graph fails the relaxed test precisely at $aTU$. Its nine bases and eight contact labels already give a cover of size 17. This is an obstruction to the weaker designation rule only.

## 6. Reproduction and interactions

Use Python 3.13.5 with assertions enabled and the supplied directory structure. From this directory run the following commands. Every comparison should be empty.

~~~sh
python3 -B ../paired.py | diff -u ../paired.txt -
python3 -B ../witnesses.py | diff -u ../witnesses.txt -
python3 -B audit.py | diff -u audit.txt -
python3 -B boundary.py | diff -u boundary.txt -
python3 -B stress.py | diff -u stress.txt -
~~~

Both original outputs reproduced. [audit.py](audit.py) reconstructs 15 distinct supplied graphs, five combined examples and the two boundary cases without importing the proposed programs. It enumerates vertex triples, checks the hypotheses and recomputes all three ranks by branching on which triangle, if any, uses a chosen edge. A triangle with two private edges can always be included by exchanging at most one other triangle. Separate edge-conflict components add. In [audit.txt](audit.txt) the columns after the name give the common rank, paired contacts, possible dual receivers, hard contacts there and unprotected hard contacts. [boundary.py](boundary.py) checks the three consecutive designations and the direct cover in [boundary.txt](boundary.txt).

[stress.py](stress.py) uses the proposed programs to construct the solutions. It independently checks each cover and packing against the input graph, recomputes the residual triangle packing and cover numbers, and checks the cost bounds and selected interactions. It uses the original names and two further permutations of heads and tips, with twelve seeds each. The eleven paired fixtures were run through both constructors. The other ten eligible fixtures used the witness constructor. All 1,152 runs passed. [stress.txt](stress.txt) reports counts and distinct tuples of spoke size, base size, comparison packing size and residual triangle count. The runs sample choice orders and do not exhaust them.

The three smaller mixed cases use a new sponsoring contact in the common receiver's row. In **mix-head** the rank is 24. The contact $aGH$ enters the comparison while both $am,an$ drop. The common leg $vL$ is bought. The residual triangles $abc,abd$ have cover and packing numbers one, and the comparison reaches 24. In **mix-special** the rank is 18. Row $a$ switches and keeps $ab$, while row $c$ still drops $bc$. The common payment $bT$ and idle hard-label payment $TO$ persist. Both the sponsoring contact $aUC$ and the isolated row contact $aAB$ fit in the comparison. The universal conclusions rely on the mathematical arguments above.

## Response

The proof now specifies the contacts tested in item 2 at the start of the exchange argument. The concluding paragraph names the exceptional-edge restriction explicitly. The rank-nine example concerns the designation rule used here.

# Independent review of the no-leg hinge theorem

**Judgment on 24 December 2026.** Pass for the stated partial theorem. I found no mathematical gap in the revised argument. This is an independent, nonblind, agent-assisted review of the written proof. There is no Lean or Rocq verification. The general T1 question and Tuza's conjecture remain open in this argument.

I reviewed `freehinges/argument.md` from the package for PR #665. The SHA-256 digest of the reviewed version is `182e57157669f5d886c04cd00ff6fabfbd552e5fa0100b6c697e7c883efd09e9`.

## Statement and source

I compared the statement with the [definition of a private triangle in the TUZA-18 report](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/REPORT.md#L10) and [Candidate T1 in the same archive](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). Both references are pinned to commit `c00eec628dfc4a61e1da1c8dee3baffce73221ba`.

Fix a finite simple graph and any specified maximum packing $P$ of edge-disjoint triangles. A private page meets the packed edge set in exactly one edge. Every member of $P$ has at least one such page, and all its pages use the same base. In the source notation, the $|P|$ bases form $R$, and the other $2|P|$ packed edges form $U$. The reviewed theorem proves the T1 conclusion for every such $P$ admitting the stated choice of pages. Each chosen tip must be nonadjacent to its owner's apex or joined to it by a base. Other pages need not have this property. The argument keeps the original $P$ when constructing a cover. It permits a tip to have another role elsewhere. The cover beyond $R$ uses at most $|P|$ edges of $U$ and meets every triangle of $G-R$.

## Checks of the reductions

1. **Contacts.** Intersecting owners have only one common vertex. With distinct tips a shared red edge of their pages would put each tip on the other base. A common vertex on either base would give a red and a packed edge with the same endpoints. A common apex would give a leg hinge. Equal tips give a shared edge exactly at a shared base endpoint. In a triangle avoiding all bases, the absence of an all-red triangle follows from maximality. A triangle with just one leg and two red edges would be a page on a leg. Two legs of a single owner would complete its base. A contributing page cannot meet the remaining triangle in a red edge because the other leg would be its hinge. Maximum cardinality now rules out replacing all contributing owners by their pages and that triangle. Thus there are two incoming legs with equal chosen tips. The head is unique because two distinct heads would need four directed legs.
2. **Two marked legs.** The partners on the two legs must share an apex or a secondary base endpoint. Otherwise the two contact triangles and two partner pages use disjoint edges. Each distinct blue connector owner has the common apex of the marked owner and a separate page avoiding that apex and the common tip. This remains valid when the connectors have a single owner. For two marks on the same leg the two partner apices differ, as do their secondary base endpoints. An opposite witness would have to use one apex and the other secondary endpoint. The displayed five triangles then use the unused pair of legs at that apex and the other partner's base, in addition to the two contacts and two pages. This excludes the extra mark.
3. **Opposite marks and groups.** In the opposite-end exchange with $r\ne t$, the only potential collision is the red edge $wh$ against the page on $vw$. It requires tip $h$. Two blue connector owners meet apex to base at $w$, so their pages are disjoint. For a doubly marked owner with different partner apices, an opposite blue mark therefore forces the third base and the orientation $w\to u$. A red $vu$ would violate the common-head rule. Outside the resulting groups a red opposite mark cannot use the third base either. Red $wu$ would give a page on $vw$ or two outgoing legs without a common head. Thus at most one such red mark remains.
4. **Group roles.** In a group, a mark of $B$ at $z$ would point back against $v\to w$ or give $A$ another mark at $z$. Each opposite blue mark of $C$ would reverse a specified connector. The opposite-end exchange bounds the extra red marks at each permitted leg by one. The three roles have respectively two, one and zero blue marks. Either marked leg of $A$ determines both partners and their order. The unique blue mark of $B$ fixes $C$, and their two remaining base endpoints fix the base of $A$. Thus a group cannot share $A$, $B$, or one of its three marked contacts with another group. Repeated use of $C$ is harmless.

## Directed cycle and the repaired coincidence

An arrow between ordinary marks preserves the head and the chosen tip. The incoming legs on a directed cycle are distinct, so the apices are distinct. The other endpoints of the bases are distinct by packing. Opposite marks must be red and the two-mark reduction fixes their partners' bases. A red partner apex equal to any cycle apex would force a loop, a forbidden color on a connector, or an extra red mark at the common head. Nonconsecutive red partner apices can coincide. In particular I allowed $u=n$ in the four-position calculation. A directed triangle has no common head, and a two-cycle would reverse a single leg. Hence four successive cycle positions suffice.

For a mark on $va$ via $p:aq[h]$, the pair $ph$ is a hinge. It rules out $p=b,r$ by the legs $hb,hr$ but permits $p=z$. In the branch $p\ne z$, $vay$ uses $va,ay$ and the connector $vy$ with $y=p$. The page $haq$ misses $wh$ since $q=w$ would repeat the base $wa$. If $vy$ is red then none of the pages uses $v$.

For $p=z$ the first exchange would reuse $vz$. The revised proof only needs an exchange here if $vw$ has a blue mark. Its partner apex $y$ differs from $z$ because $w\to z$ is already packed. Thus the two-mark reduction gives $Y=y:wq[h]$ with the same $q$ as $L=z:aq[h]$. The revised insertion uses $wz$ in $zqw$, $vw$ in $vyw$, and $vz$ in $vaz$. These use three distinct pairs of legs from $B,D,L$ after including $wbh$. The page $haq$ uses the base of $L$, while $wq$ is the base of $Y$. In both branches $y=t$ uses the remaining leg of $A$ and needs no additional page.

For other blue $vy$, the owner $F$ at $v$ is additional. Its page cannot touch $wh$ or the red sides of $haq$ because $w,h$ cannot be base endpoints and $h$ cannot be a tip of $F$. To meet the remaining red sides, $F$ needs tip $x$ and secondary endpoint $b$ or $r$. For $b$, the two connector pages at $w$ are disjoint by their apex and base roles there. For $r$, $y=d$ would repeat the base $rd$ with a distinct owner. The only possible collision of the last connector page with $vu$ requires $e=v$ or $j=v$. The former gives a directed triangle, the latter a second mark at $z$ through $l$. Each alternative exchange therefore augments the packing. When $p=z$ and $vw$ has no blue mark, uniqueness of the owner of $z\to a$ gives the required uniqueness at $va$.

## Coverage and budget

* Slots measure total payments in the two covers. The first two roles of each group reserve exactly three slots, and the remaining slot of $B$ provides a payment on $wb$. Each leg of a third owner $C$ receives a payment even when that owner serves several groups. The several-mark rule uses both slots of its owner. Thus the instruction to pay unmarked legs applies to available, unreserved slots only. Red contacts with no remaining slot have already received double coverage.
* An ordinary mark's partner cannot have an opposite blue mark or multiple opposite red marks. This excludes all unpaid partners except legs carrying an ordinary mark. In the resulting directed graph a predecessor can consume a successor slot only by paying the successor leg in both covers. Further predecessors can then skip that payment. Processing away from the sources and toward the cycles preserves this invariant. A cycle with such a double payment can be cut there. An untouched even cycle uses one double payment for each successive pair.
* On a remaining odd cycle of length $m$, the payment on leg zero opposite the first connector and the $(m-1)/2$ double payments cost exactly $m$ slots. An unpaid first connector forces its owner $D$ to have a single blue mark on $va$ with connector $vz$. Outside groups the reserved slot of $D$ buys $vw$ in cover zero, while the cycle buys $vz$ in cover one. The payment on $va$ in cover zero completes $vaz$ with its connector present.
* If $D$ is second in a group, $yz$ has two distinct blue marks from the triangles with $v$ and $w$, so it was paid in both covers. The three group slots buy $yv$ twice and $vw$ once. All three contacts of this group then satisfy the extra condition, including $vaz$. The exceptional reserve cannot be claimed by a different cycle. Its unique owner in the second role, or the single-mark owner outside groups, fixes $vz$. The ordinary mark on this leg is unique and has only one successor.
* For a remaining group the additional contact $Q$ needs coverage in both covers and either one payment on its connector or a double payment on an incoming leg. The proof preserves this extra condition for every blue contact. A group with $Q$ settled costs at most three more payments. Dependencies have outdegree at most one by disjointness of group contacts. On a cycle of $k$ groups, $s$ identifications through first contacts leave at most $k-s$ distinct first connectors when $s<k$, including the two-group case. Paying these twice and completing the remaining contacts costs at most $3k-s$. For $s=k$ the cost is at most $2+2k\le 3k$. Payments persist, so any number of groups can depend on a single settled contact.

The total number of leg payments in both covers is at most $2|P|$. Taking the smaller cover and adjoining the bases establishes the stated conclusion.

## Reproduction and limits

Python 3.13.5 with assertions enabled was used. No third-party package is needed. In the proof directory I ran

```sh
python3 -B verify_exchanges.py
python3 -B verify_payments.py
```

Both outputs matched the supplied logs byte for byte. The 23 exchanges gave 7,560 oriented edge alignments. The payment checker passed the ordinary exceptions, 423 group transitions and 27 local group-cycle transitions.

In the directory containing this report I ran the independent scripts

```sh
python3 -B check_quotients.py
python3 -B check_cycles.py
```

[The quotient check](check_quotients.py) enumerates vertex identifications on the local words needed for each cycle exchange. It allows two words to name the same owner if apex, unordered base and chosen tip agree. It requires pairwise edge-disjoint distinct owners, valid colors and hinge restrictions, and only the indicated additional inequalities. It checks the edge inventory, distinct removals and gain of one triangle. [The output](quotients.log) gives 1,256 surviving assignments summed across the cases, including both choices of equality between $u$ and $n$ in the $c=r$ cases. These counts refer to local assignments. Different assignments can describe the same graph.

[The cycle check](check_cycles.py) treats abstract arrow graphs with terminal vertices allowed and cycles of length at least four. It tested 22,562 such labeled graphs on one through six vertices, with fixed terminal masks and variants for odd cycles giving 26,114 runs. It also checked all 88,569 words of contact positions on group cycles of lengths two through ten. [The output](cycles.log) records the totals. These bounded tests supplement the unrestricted counting and exchange arguments above.

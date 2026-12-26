# Packing with a common set of heads and arbitrary page tips

**Reviewed partial theorem for [Tuza's conjecture](https://github.com/ProgramComputer/open-math-research/issues/343).** This argument uses the [ordinary-contact lemmas](theorem.md). It removes the separation of tips and the restrictions on reciprocal pairs. The head set still separates the bases from the exterior vertices of the external members. See the [independent review and reproductions](checks/review.md). There is no Lean or Rocq verification.

## 1. Statement and plan

Let $G$ be a finite simple graph. A packing consists of edge-disjoint triangles. Given a packing, call its edges packed and all other edges unused. A page is a triangle having exactly one packed edge. Its third vertex is its tip.

**Theorem 7.** Suppose a maximum packing admits a vertex set $U$ such that every member is of one of the following types.

- An internal member lies in $U$ and has a page on each of its edges.
- An external member $abR$ has $a,b\in U$ and $R\notin U$. It has a page on the base $ab$ and no page on either leg $aR,bR$.

Then $\tau(G)\le 2\nu(G)$. Here $\tau$ counts the fewest edges meeting all triangles and $\nu$ the most edge-disjoint triangles.

Call vertices in $U$ heads. We use lowercase letters for heads and capitals for exterior vertices. A tip itself may play either role. Fix a page tip for each external member. For each internal member its three pages use a single common tip. Indeed pages on different edges through distinct tips would replace the member by two disjoint triangles. Comparing with a page on a different edge gives uniqueness on each side.

Pay all bases. On each internal member pay an arbitrary edge and the unused edge from the opposite head to its common tip. All pages have been hit. It remains to spend one edge per external member on average.

We first describe the remaining triangles as contacts between legs. The earlier argument controls contacts whose participants have a common tip. Other contacts can be covered by paying targeted legs, but these payments may consume the budget of members with ordinary contacts. We handle a target with no outgoing request by a short exchange. Two members that target each other require coordinated choices. We construct two covers, spending at most twice the remaining budget in total.

## 2. Three kinds of contact

At a fixed exterior vertex $R$, the bases of members $abR$ form a matching. If the chosen tip of $abR$ is $d$ and $dR$ is packed in $dcR$, draw an arrow from $abR$ to $dcR$ targeting $dR$. Each member sends at most one arrow. Two members that point to each other form a **reciprocal pair**. Write such a pair as

$$
abR\text{ with tip }c,\qquad cdR\text{ with tip }a.
$$

The central legs are $aR,cR$, and the fringes are $bR,dR$. The edges $ac,bc,ad$ are unused. The fourth edge $bd$ need not be present.

**Lemma 8.** Every triangle still requiring a payment has two packed legs. We can use the following rules to cover them.

- An E contact $aRS$ has exterior connector $RS$.
- A P contact $adR$ has connector $ad$ packed in an internal member.
- A D contact $adR$ has unused connector $ad$.

In a reciprocal pair as above, set aside the triangle $bdR$ if $bd$ is unused or packed in an internal member. Call this triangle exceptional. A nonexceptional D contact is hit by a targeted leg. The E and nonexceptional P contacts will be called ordinary. All members of an ordinary contact, including the internal member of a P contact, have the same chosen tip.

*Proof.* Use all contacts of these types for the argument, even those already hit by a payment. There is no exterior triangle, since every exterior edge is unused. A triangle with just one head must have both legs packed. Otherwise it is disjoint from the packing or a page on a leg.

Consider a triangle on three heads without a base. Unless it is already a member or page, two or three edges come from distinct internal members. In the two-edge case $abc$ with members $abf,bcg$, replace these by $abc$ and the pages on $af,cg$. In the three-edge case with members $abf,bcg,cah$, insert $abc$ and the pages on $af,bg,ch$. The extra heads are distinct and outside $abc$ by packed-edge disjointness. These pages are compatible since each internal tip is excluded from every other participating member by the packed edges at the shared head. In particular neither page of the two-edge exchange can use $ac$.

For $adR$ on two heads we may assume $ad$ is not a base. If $ad$ is unused both legs must be packed. If $ad$ is in an internal member $adf$ and there are no packed legs, the triangle is a page. If only $aR$ is packed, say in $abR$, replace these two members by $adR$ and the pages on $ab,df$. The internal tip cannot be $b$ or $R$ by the packed edges $ab,aR$, so its page misses the unused $dR$. The tip on $ab$ cannot be $d$ or $f$ by the packed edges $ad,af$.

For a D contact let the members be $abR,dcR$. If their chosen pages use $ad$, the other leg of the contact is targeted. Otherwise, the contact and both pages give a gain unless the pages collide. A collision then requires tips $c,b$ respectively, so this is the exceptional triangle of a reciprocal pair.

For an E contact the members share a head and their pages would be disjoint if their tips differed. Neither page can use $RS$. Thus the contact and the pages force a common tip. For a nonexceptional P contact take $abR,dcR$ and the internal member $adf$. The two external pages cannot collide. A collision would require tips $c,b$ as $ad$ is packed, which would be the exceptional case. The internal tip is different from $b,c,R$ by the packed edges $ab,dc,aR$. Use $adR$, both external pages and the page on $af$. This gives a gain unless the tips on $ab$ and $af$ agree. Indeed $f$ cannot be the tip on $dc$ since $df$ is packed, nor the tip on $ab$ since $af$ is packed. Using the page on $df$ instead forces the other equality. This proves the lemma.

All gains below use edges of the removed members and specified unused edges only. The [finite check of displayed replacements](all_tips_check.py) supplements their direct verification.

## 3. Reciprocal pairs with an exceptional triangle

**Lemma 9.** No leg of a reciprocal pair with an exceptional triangle has an ordinary contact.

*Proof.* Write the pair as in §2. If $bd$ is packed in an internal member $bdl$ with tip $y$, include this member in every removal below and include its page $bly$ in every replacement. If $bd$ is unused, no supplement is needed. The supplement avoids all other edges of the replacement. Indeed $l,y$ are different from $a,c,R$ by packed edges or the given unused edges. Every other unused head edge in the displayed exchanges apart from $bd$ touches $a$ or $c$.

For E, by symmetry it suffices to test $bR$ and $aR$. For P at one of these legs $uR$, let the partners be $ufh,fgR$ with tip $c$. The heads $f,g,h$ avoid $a,b,c,d$ by the matching at $R$, the packed base $ab$ and the packed or unused edges at $c$. For E via $z$, the head $z$ is outside the pair since the base at $S$ is packed and $zc$ unused.

| Contact | Remove besides $abR,cdR$ | Insert, before the possible supplement |
|---|---|---|
| $bRS$ | $bzS$ | $Rac,RSb,abd,bcz$ |
| $aRS$ | $azS$ | $Rbc,RSa,abd,acz$ |
| $bfR$ | $bfh,fgR$ | $Rac,Rbf,abd,bhc,fgc$ |
| $afR$ | $afh,fgR$ | $Rbc,Raf,abd,ahc,fgc$ |

Each row gives a gain. Interchanging the two sides proves the claim.

## 4. The owner of a targeted leg

An external member will be called active if at least one of its legs has an ordinary contact. For each inactive member outside a reciprocal pair, pay the targeted leg if there is an outgoing arrow. Use this member’s own budget. Reserve both payments of every reciprocal pair for §§6–7.

**Lemma 10.** Let $abR$ point to $dcR$, and suppose $aR$ has an ordinary contact. Write $t$ for the tip of $dcR$. Either $dcR$ sends no arrow or it belongs to a reciprocal pair. In the latter case the targeted leg $dR$ is central.

*Proof.* In type E let the auxiliary member be $aeS$ with tip $d$. In type P let the auxiliary members be $ahf,hgR$, both with tip $d$. The respective exchanges are

| Remove | Insert |
|---|---|
| $abR,dcR,aeS$ | $aRS,bRd,dct,aed$ |
| $abR,dcR,ahf,hgR$ | $ahR,bRd,dct,afd,hgd$ |

In the first row $e\ne c$ as $ed$ is unused. In the second, the six heads $a,b,c,d,h,g$ are distinct by the matching at $R$. Also $f$ differs from them, in particular from $c$ since $cd$ is packed. To avoid a gain the page $dct$ must meet one of the other triangles. This requires

$$
t\in\lbrace a,b,e\rbrace \quad\text{or}\quad t\in\lbrace a,b,h,f,g\rbrace
$$

respectively. Every listed head with a packed leg at $R$ belongs there to a member with tip $d$. For $e$ this follows by E via $eS$. For $f$ it follows by P via $af$, since the active owner $abR$ cannot be in an exceptional pair by Lemma 9. Thus if $tR$ is packed, the member owning it points back to $dR$.

In particular a reciprocal pair with an exceptional triangle cannot receive an arrow from an active member. For if its central counterpart $t$ above is $a,b,h$ or $g$, the member containing $tR$ is active in the displayed contact. For $e,f$ it is active in the additional contact just used. Either conclusion contradicts Lemma 9. This also proves that an arrow from an active member never targets the fringe of a reciprocal pair.

## 5. Targets with no outgoing arrow

For each member without an outgoing arrow, form a group with all active members pointing to it. Include even groups with no incoming arrows. Such groups are disjoint. For the target $dcR$, partition its incoming members by whether they target $dR$ or $cR$. Use one payment from each nonempty class to buy the corresponding leg.

**Lemma 11.** Among the ordinary contacts still incident with the group, distinguish their origins as either incoming class or the target member itself. Ignore the contacts on the legs already bought at this target. If two or more origins supply contacts, all those contacts are E through one common connector.

*Proof.* First take contacts on an incoming $abR$ at $aR$, and at the target's opposite $cR$. The chosen tips $d,t$ differ. Apply the exchange of Lemma 10 at $aR$ without the page $dct$. Instead add the contact at $cR$ and the necessary auxiliary pages. For E via $cjV$ this adds $cRV,cjt$. For P via $cjl,jkR$ it adds $cjR,clt,jkt$. Either gives a gain of one unless there is a collision.

The two lists of auxiliary members are disjoint by their tips, and the second cannot contain the incoming member for the same reason. The second set of auxiliary pages does not use $d$ as a head, by the packed base $dc$ and the matching at $R$. Thus no two auxiliary pages from the different lists can share an edge. The pages also miss the unused connector $bd$ of $bRd$. Only two E contacts through the same connector prevent the gain.

For two incoming members targeting opposite legs, use both exchanges of Lemma 10, omitting the target page from each. Each uses one leg of the target and neither uses the target base. There is a gain of one because the target is removed only once. The auxiliary pages of the first use $d$ but not $c$, and those of the second use $c$ but not $d$. The two D contacts each use one of the target heads and the opposite head of the respective incoming member. Their connectors miss the auxiliary pages for the same reasons. Only a common exterior connector can prevent the gain.

Applying the conclusion to each pair from different origins gives the assertion.

With multiple origins, use the target's one payment to buy the common connector. With only one origin, restore the full budget of one per member at this origin. If this is an incoming class, its one payment spent on the targeted leg is replaced from the target's budget. If the only origin is the target itself, its own budget is intact. With no origin no further payment is needed. In all cases only members with restored budgets can still have outstanding ordinary contacts in the group.

## 6. Reciprocal pairs exposed on a fringe

For every reciprocal pair with an exceptional triangle, pay both legs of one side. This meets every contact between its two sides. By Lemmas 9–10, there is nothing more to do there. All other incoming arrows to the pair are paid by inactive members.

Now let $abR,cdR$ have tips $c,a$ with $bd$ absent or already paid as a base. Paying the two central legs meets every contact between them. We may instead pay both legs of either side. Both options cost two, but taking a side may expose the opposite central leg. We will use the following restrictions to make that choice.

**Lemma 12.** A fringe has no ordinary P contact. Suppose $bR$ has an E contact through $RS$, with partner $bzS$ of tip $c$.

1. The leg $zR$ is not packed.
2. Neither central leg has an ordinary P contact.
3. Every E contact on the opposite side $cR,dR$ uses $RS$. An E contact at $aR$ through a different connector must have partner $azT$ for some $T$.
4. If an active member outside the pair sends an arrow to either center, then all its ordinary contacts and all fringe contacts of the pair are E through the same connector.

*Proof.* An ordinary P contact at $bR$ would have partners $bfh,fgR$ of tip $c$. Replace the pair and these partners by

$$
Rbf,\quad Rad,\quad Rcg,\quad abc,\quad cfh.
$$

This proves the first assertion by symmetry. For the rest, $z$ lies outside $a,b,c,d$ since $bz$ is packed and $zc$ unused.

If $zR$ were packed its member would have tip $c$ by the E contact $zRS$. Apply the first row of Lemma 10 to this member and its target $cdR$. The target tip $a$ would have to be a head of that member or the head $b$ of its E partner. Both are impossible since $aR$ belongs to $abR$. This proves part 1.

To check part 2, let $ufh,fgR$ be the partners for an ordinary P contact at $uR$, with $u=a$ or $c$. Their tip is $c$ or $a$, respectively. In either case $f,g,h$ avoid the four heads of the pair. In particular $h$ cannot be the mate's head by base disjointness, nor either head of the opposite side by its required unused edge to the common tip. By part 1, $z\notin\lbrace f,g\rbrace$. For $u=c$ we also have $z\ne h$ since $cz$ is unused. The following exchanges remove $abR,cdR,bzS,ufh,fgR$.

| Central head and identification | Insert |
|---|---|
| $u=a$, $z=h$ | $Raf,Rcg,RSb,abh,acd,cfh$ |
| $u=a$, $z\ne h$ | $Raf,Rcg,RSb,acd,bcz,cfh$ |
| $u=c$ | $Rad,Rcf,RSb,ach,bcz,afg$ |

For part 3 suppose a second E contact at $uR$ uses $RT$ with $T\ne S$ and partner $uyT$. Here $y$ is outside the pair by the same base and tip test as for $z$. Equality $y=z$ is impossible for $u=c$, since $cz$ is unused. For $u=d$ it gives the entirely unused triangle $acz$. For distinct $y,z$, remove the pair and the two E partners. Each row gives a gain.

| $u$ | Insert |
|---|---|
| $a$ | $RSb,RTa,Rcd,bcz,ayc$ |
| $c$ | $RSb,RTc,Rad,bcz,cya$ |
| $d$ | $RSb,RTd,Rac,bcz,dya$ |

For part 4, take an outside active member pointing to $cR$. The case of $aR$ interchanges sides. Its own ordinary contacts must involve the central head $a$ in their auxiliary members, by the collision list in Lemma 10. A P contact would therefore yield an ordinary P contact at $aR$ or $bR$. Indeed if the auxiliary external member contains $a$ it is $abR$, and if the third head of the internal member is $a$, use its edge to the contacting head. Both conclusions have been excluded. For an E contact through $RT$ on the outside member's leg $fR$, the partner must consequently be $faT$. This gives an E contact at $aR$ through $RT$. If the fringe contact is on the opposite side, part 3 gives $T=S$. If it is on the same side, $T\ne S$ would force $f=z$, contrary to part 1. This applies to every choice of contacts and proves part 4.

## 7. Two choices at each remaining pair

Build two covers, making all previous unconditional purchases in both. Handle each remaining reciprocal pair as follows.

- If neither fringe has an ordinary contact, keep the two central legs in both covers. All outside active members pointing here keep their own budgets.
- If some fringe has an ordinary contact and an outside active member points here, keep the central legs in both covers. Use one such outside member's budget to pay the connector in Lemma 12(4) in both covers. This covers that member's ordinary contacts as well as the fringes. All other incoming active members retain their budgets.
- In the remaining case no outside active member points here. If only one fringe has ordinary contacts, take the side containing it in both covers. If both fringes have ordinary contacts, take one side in the first cover and the other in the second.

Inactive incoming members have already paid their own targets, so changing sides causes no loss on those arrows.

**Lemma 13.** Every ordinary contact at a central leg omitted by these choices is met in the cover omitting it.

*Proof.* Suppose $aR,bR$ are bought, exposing $cR$. The fringe $bR$ has an E contact through $RS$ via $bzS$. By Lemma 12 a contact at $cR$ is E through this same $RS$. The owner of $cS$ has tip $a$ by the common-tip property, and $bzS$ has tip $c$. Thus $bzS$ targets $cS$. It cannot be reciprocal with the owner of $cS$ because $a$ is neither $b$ nor $z$.

Consequently $cS$ is targeted by an outside active member. By Lemma 10 either its owner has no outgoing arrow or $cS$ is a central leg of a reciprocal pair. In the former case §5 bought $cS$. In the latter the first two rules of this section keep $cS$. The symmetric argument handles the other central leg.

Only the last rule, when both fringes have contacts, can still leave a required fringe payment. Consider an E contact $bRS$ via $bzS$ as above. If $bR$ is omitted in one cover, request $bS$ in that cover. Its owner cannot belong to a reciprocal pair. Otherwise its tip $c$ requires a packed $cS$ and the contact $cRS$ forces the owner of $cS$ to have tip $a$, different from $b,z$.

## 8. The requested legs are isolated from other demands

**Lemma 14.** If the mate $zS$ of a requested leg $bS$ has any ordinary contact, the only ordinary contact at $bS$ is the one requesting it.

*Proof.* Within a connected group of members linked by full ordinary contacts the chosen tip is common. Count an internal member supplying a P connector as one of the linked members. Every participating external and internal member in each local exchange carries this tip. It differs from every participating head and exterior vertex, since no member contains its own tip, and supplies unused edges to all participating heads. Therefore [Lemma 3 of the unused-vertex argument](theorem.md) applies with this tip for $x$. Its hypotheses concern only the indicated members, unused exterior connectors and unused spokes from the common tip.

Suppose $bS$ has a second E contact via $bfT$. Rule 1 of that lemma forces an internal member $zaf$ and a P contact at $zS$ with partner either $agS$ or $fgS$. Suppose instead that the additional contact at $bS$ is P. Rule 2 of the same lemma excludes E at $zS$ since $zR$ is not packed by Lemma 12. The P alternative gives internal members $bgh,zah$ and external member $gaS$. In all cases the additional members have tip $c$. Their heads therefore exclude $c,d$ because $cd$ is packed. The other distinctness conditions follow from the indicated packed edges and the matching at $S$.

Remove $abR,cdR,bzS$ and the three additional members shown below.

| Additional members | Insert |
|---|---|
| $bfT,zaf,agS$ | $Saz,Rad,Rbc,STb,abf,acg,czf$ |
| $bfT,zaf,fgS$ | $STb,Rad,Rbc,Szf,abf,acz,cfg$ |
| $bgh,gaS,zah$ | $abz,RSa,Rbc,Sbg,acd,agh,czh$ |

Each row replaces six members by seven. This proves the lemma.

## 9. Completing the covers

All D contacts are covered. In particular any nonexceptional D contact whose target is no longer paid would have to come from the reciprocal partner itself, and the two purchased legs of one side meet all contacts within the pair. The purchase in §6 covers the exceptional triangles isolated in §3.

Retain every external member with its full unspent payment in each cover. Between their legs keep ordinary contacts still requiring payments, deleting those already met in both covers. Keep the individual requests of §7 as flags, omitting requests for contacts already met in the required cover. No request for an unpaid contact can point outside the retained set, by the accounting in §§5–7. In detail, outside it the ordinary contacts of nonpair members are already met by targeted legs or a purchased connector. The request partner cannot itself belong to a reciprocal pair.

Repeatedly discard a pair of mates if one leg has degree zero in this graph and has no flag. Pay its opposite leg in both covers. This covers every demand and request removed in that step. Every leg left has an ordinary contact in the full graph, including a leg whose only remaining obligation is a flag. By Lemma 14 every flagged leg left has exactly one request and is isolated in the graph of remaining contacts.

The remaining graph is bipartite by the cycle proof of [Lemmas 3–5 and Theorem 1](theorem.md). Indeed the exchanges in each connected group of ordinary contacts use the common tip as in Lemma 14. Additional P contacts inferred in those lemmas cannot be exceptional by Lemma 9, since the involved legs already have ordinary contacts or their mates do. Including the inferred contacts thus preserves the common tip for every member of each exchange. This justifies using the full ordinary contact graph for the auxiliary contacts in the cycle proof. Every mate still has a full ordinary contact, and a P triangle at a fixed internal member is absent because we paid an edge of that member.

Assign one side of a bipartition to each cover, putting each isolated flagged leg in the requested cover. Every remaining ordinary contact is met in both covers. Each remaining member contributes two legs in total, so the combined cost of the two covers is at most $4\nu(G)$. The cheaper proves the theorem.

## 10. Checks and scope

Use Python 3.10 or later with assertions enabled. No third-party packages are required. From this directory run

```sh
python3 -B check.py
python3 -B all_tips_check.py
```

The first checks the local contact alternatives used in Lemma 14 and §9. Expect the six counts in Lemma 3 and a pass on 278 profiles. The second checks the displayed exchange templates in Lemmas 9–12 and 14, including the exceptional-edge supplement. It uses distinct symbols unless an identification is displayed. Expect `PASS. 28 exchange templates.` The discussion in each lemma accounts for the other possible identifications. These are finite supporting checks. The general reduction and the two-cover argument are on paper.

ProgramComputer used OpenAI Codex for the investigation. The reciprocal-pair payment options and use of two covers are related to the repository's [earlier all-leg argument](https://github.com/ProgramComputer/open-math-research/blob/31720312afce743631ba45d03e64dcc15652521e/topics/tuza/connections/packing-units/interactions/all-leg/argument.md). Here an external member can have no targeted leg at all, and internal members can interact freely with the external members under the stated head condition. [AI Math Experiments, TUZA-29 C1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/C/statement.md) treats common-tip pairs with an unused connector. The [source comparison](comparison.md) gives context. The theorem leaves open the case of overlapping head and exterior roles or packed members without pages. It does not imply the unrestricted conjecture.

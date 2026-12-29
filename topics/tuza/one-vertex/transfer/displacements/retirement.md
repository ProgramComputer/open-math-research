# Retiring leaves in the matching transfer

Partial result for Tuza #343, 29 December 2026 UTC. See the [independent agent-assisted review](paired-review/retirement-review/review.md). No Lean or Rocq coverage.

## 1. Purpose and statement

A request at $aT$ issued by $abR$ can conflict with an active leg $cT$ of $acT$. For example, take $aRS$ and $cTV$ with partners $ahS,chV$. Their common outside head $h$ prevents the usual two-spoke exchange. As [the local obstruction analysis](obstructions.md) shows, this failure always involves a leaf of the internal ordinary graph. We want to keep that leaf's base, so that its alternates need no requests. Many such leaves may share a center. Buying their legs separately could cost arbitrarily much, even though at most one of their contacts can be packed at the center.

Start with the standing ranks, native packing and one-leg hypothesis of [the path argument](paths.md). Use the local tests of [the witness argument](witnesses.md) with [the packed common-leg replacement](packed.md) for test 3 at equal incoming heads. We modify the hypotheses as follows.

* Choose a set $L$ of exposed native owners. Each has exactly one internal ordinary contact. Its other endpoint, called the center, lies outside $L$. One center can have arbitrarily many leaves. Below, *leaf* means a member of $L$.
* A contact $aRS$ on $abR,ahS$ has a paired collision when $bhT$ is native and $aT$ exists. If the unique contact of a leaf has a paired collision, require its center to have **another** internal ordinary contact whose label has just one internal contact. Choose one such additional contact and call it a starter. Reuse is allowed.
* In the local tests omit requests **from** leaves. Retain every contact, all receivers, all partners and all tests on the other possible requests. In particular a leaf can still witness a request by its center. In the extra cancellation safeguard of test 2 and the paired-dependency condition for equal heads in test 3, omit pairings involving a leaf.

**Theorem 1.** With these hypotheses there is a subgraph $J\subseteq F[U]$ for which

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J).
$$

Thus the transfer still follows if Tuza's inequality holds on all subgraphs of the heads. We keep every leaf base. The key is to protect only one contact at each center, then use the center's active leg to cover all its leaves. Ignoring the other leaf contacts during promotion allows their tips to carry alternates. A label with competing contacts needs an additional check.

## 2. Assignments, payments and protections

Use the [paired procedure](paired.md), [designation timing](joint.md) and [waiting steps](packed.md). Here are the changes. A leaf will not issue requests or become a source. Nonleaf owners at every assigned contact receive permanent support and issue every clean request as before. At the outset assign the starter contacts, all on private labels. This is consistent even for repeated choices. Process all their requests before the first designation.

A dirty alternate of a nonleaf with a leaf partner now has an assigned clean witness. Indeed its starter has a different partner head by uniqueness of the corresponding base. The colliding native triangle already owns the incoming leg at that alternate. Thus the starter does not have the same collision. The other endpoint, the leaf, never drops its base. Consequently cancellation of the clean request can be handled by marking just its actual source. Likewise if the incoming leg itself replaces a pair of requests at a flexible receiver, no other dropped alternate needs their original leg through this pairing. This proves the two omissions allowed in the last hypothesis. Use the unchanged tests and payments for all other issued requests.

A center becomes *reserved* when we protect one of its leaves. This choice is permanent, with at most one protected leaf per center. Protection requires assignment of the contact between them. A guarded tip is one with a blocked supported nonleaf or a blocked protected leaf. The only admissible targets are blocked unsupported nonleaves and blocked unprotected leaves, subject to the usual reservations for earlier steps and flexible designations. The one blocked owner at a guarded tip can never be a target.

After each designation apply the following rules.

1. On an unassigned internal label with a contact touching a blocked nonleaf, assign any such contact.
2. On another unassigned internal label, if a contact touches a blocked leaf whose center is unreserved, assign one such contact and protect that leaf. Leave remaining labels pending. Recheck them after each later designation.
3. On any assigned contact touching a blocked leaf, protect that leaf if its center is still unreserved. This includes earlier assignments, in particular starters.

Process protections immediately. These rules keep all preceding assignments.

**Lemma 2.** Every unprotected blocked leaf has a reserved center or has a center that is unblocked and can never be displaced. Each old supported blocked nonleaf stays supported. Each old unsupported blocked nonleaf stays unsupported. No unprotected blocked leaf becomes protected at a later stage.

*Proof.* At the close of these rules any unassigned label of a blocked leaf already has its center reserved. The same holds if the assignment was to its own contact and the leaf was left unprotected. If another contact took that label by rule 1 or 2, the other contact has a guarded tip. It must be the tip opposite the blocked leaf, since at the leaf's own tip there is only one blocked owner and its only contact on the label was bypassed. The guard there is a different owner from the center. The center has just one active leg, namely the leg of the bypassed contact, and one head and the label determine the contact. Thus the center is unblocked at a guarded tip forever. Starters cannot bypass a contact since their labels are private.

All labels touching a blocked nonleaf have permanent assignments by rule 1, so that its support status cannot change. Both reasons for leaving a blocked leaf unprotected persist. No later blocking occurs at either tip of an extra assignment made by promotion, since both tips already have blocked owners. We check new assignments of that kind in Lemma 3. $\square$

## 3. Modified rows and promotion

Keep the ordinary list entries at designated tips, using permanent replacements as in the path construction. Define the **retained graph** in each row to have only the following ordinary edges between listed legs.

1. Contacts between two nonleaves.
2. Contacts between a protected leaf and its own center.

A row is live if this graph has an edge. The graph can gain edges even between two entries that already exist when we protect a leaf.

On temporary lists consider all displacements, including waiting ones, together. At each listed unreserved center with one or more temporarily displaced leaves adjacent to it, choose one such leaf, protect it and retain its contact. Promote every free provisional step and every temporary displacement incident with a retained edge. In particular promote the center if it is a temporary displacement on a newly protected contact. No other contact of a leaf by itself causes promotion. Use this same test on the waiting lists before computing availability after new designations. As in the packed argument, cancel a waiting step that is still unpromoted when its receiver becomes fixed.

**Lemma 3.** Retained edges persist. They are assigned to their contacts, possibly by a new assignment on promotion. Every permanently displaced leaf is protected. Every permanently displaced nonleaf has an assigned witness and remains listed in a live row.

*Proof.* A blocked nonleaf target has no incident retained edge. Indeed an edge to another blocked nonleaf would have to receive its own assignment by rule 1, since both blocked owners have their sole active legs there. An edge to a blocked protected leaf has its assignment by protection. An edge to a displacement is impossible because the displaced tip is a target tip, so assignment to a blocked nonleaf on that label can only use the first tip, supporting its blocked owner. A blocked unprotected leaf has no retained edge by definition. Thus changing target entries removes no retained edge.

For details of the assignments, consider first two tips eligible for steps, including permanent and temporary target tips. No earlier assignment by rule 1 or 2 can occupy their label, since either rule gives a guarded endpoint. A starter can only be the very contact in question. An earlier extra assignment from a promotion would require both tips to have been selected permanently already. Thus a new edge between displacements can take its own assignment. A bypassed blocked leaf on this label already has a reserved center by Lemma 2 and availability of both tips. The new assignment does not involve its blocked owner. Any temporary leaf protected here has the corresponding new contact assigned to its center.

When a new retained edge connects a displacement with a blocked nonleaf, rule 1 or a private starter must already give the edge its own assignment. Indeed any other assigned contact from rule 1 or 2 would need a guard at the displacement tip or the sole active leg of the blocked endpoint. The former is impossible, and the latter determines exactly this contact. This also covers an assignment made earlier than the blocking at the nonleaf tip. When instead the blocked endpoint is a protected leaf, the contact is permanently assigned by protection.

These checks apply to the initial blocked lists and to later additions. Extra assignments between displacements find both tips already designated. Such assignments cannot bypass a newly blocked leaf requiring protection. All displacements touching a new retained edge are promoted together, so the edge persists. This proves the claims and completes the induction with Lemma 2. $\square$

In particular no permanently displaced leaf can have an unlisted center. At termination every unpromoted displacement has no retained edge in the temporary lists. Any unprotected temporarily displaced leaf has either a reserved center, or a center outside those lists. In the latter case a blocked center could only be a removed target. It cannot be one. A blocked unsupported nonleaf at the center would make rule 1 incompatible with the displacement tip, as in Lemma 3. Thus in this latter case the center is unblocked and undisturbed. Its active allowance pays the contact. An unlisted reserved center is likewise unblocked, since protection assigns its active leg. A temporary displacement of that center would be promoted against its protected leaf.

A protected contact at a listed center persists as a retained edge. An unlisted reserved center becomes an extra source whenever its row is live. In the comparison we can exchange its native for its protected contact. Use the ordinary sponsorships of [Section 3 of the paired procedure](paired.md#3-extra-available-sources) for nonleaf pairs only. A collision with neither endpoint listed, possible for a private starter, needs no sponsorship. Neither endpoint can drop its base through that contact while it is their only assignment and both are unlisted. If one endpoint of a sole assigned collision is listed, that endpoint must be blocked, since a permanent displacement has an incident retained edge. A blocked nonleaf has its final set of assignments by rule 1. Hence the old sponsorship proof applies.

An unlisted sponsor later becoming a reserved center changes to the new category. Its old sponsoring collision has ceased to be unresolved, as the protected contact gives a second assignment. Its old partner cannot require another sponsorship. Discontinue the old sponsoring exchange and use the protected contact instead. Listing a sponsored owner or unlisted reserved center makes it a listed nonleaf source. No earlier step is lost in either transition. In particular a final sponsor and an unlisted reserved center never coincide. Neither can be temporarily displaced at termination, since the corresponding retained edge would force promotion.

With precisely these sources in live rows, the designation, waiting and provisional rules otherwise agree with the packed argument. Promotions continue to use new tips, and the waiting decisions at a designation can be made only once per endpoint. Hence the procedure terminates.

## 4. Two covers

Use the notation $D,p,g,l,r$ of [the path argument](paths.md) and $w$ for the number of final waiting steps. In live row $i$ use the following counts.

* $N_i$ counts supported blocked nonleaves and $B_i$ counts blocked protected leaves.
* $P_i$ counts permanent displacements in the row and $R_i$ counts the leaves among those displacements.
* $c_i$ counts listed reserved centers and $u_i$ counts unlisted reserved centers.
* $s_i$ counts final ordinary sponsors and $o_i$ counts outgoing permanent or waiting steps.
* $z_i$ counts unresolved nonleaf pairs with both owners listed.

Protection is one-to-one with reservation, so $B_i+R_i=c_i+u_i$. The number of available sources is

$$
A_i=N_i+P_i-R_i+u_i+s_i-o_i.
$$

Every available source has its own assigned witness. For the final provisional graph keep all alternate edges to eligible targets with inactive incoming leg. As before a minimum vertex cover of this bipartite graph costs $l$.

Buy the $c_i$ listed centers' active legs in the base cover. Remove these centers, the leaves and the $z_i$ isolated paired edges from the retained graph. Those isolated pairs do not touch reserved centers since that would give them another assignment. Let $m_i^0$ be the remaining matching number. Use the following number of ordinary contacts in the comparison.

$$
m_i=c_i+z_i+m_i^0.
$$

Indeed the protected contacts at listed centers are disjoint, and no remaining matching uses their legs. Cover all ordinary contacts of that row with at most

$$
c_i+z_i+2m_i^0-[m_i^0>0]
$$

new purchases in the base cover. The last term uses the triangle-free row estimate in the path argument. For clarity, every ignored contact at a leaf is covered as well. A blocked unprotected leaf has its contact paid at a reserved or undisturbed center by Lemma 2. The same is true for the unprotected temporary displacements by Lemma 3 and the subsequent observation. An undisturbed unblocked leaf has its own active payment. Every protected leaf has its center paid, by the listed purchase or the unblocked allowance. Thus we can omit every permanent, provisional and waiting displacement allowance in the base cover as before.

In the spoke cover use the packed construction with the $A_i$ sources above. Buy the $N_i+B_i$ blocked active legs in the row. All protected leaves have a paid active leg in a live row and all reserved centers also have one. In an inactive row no protected leaf can meet a listed center, because their contact would be a retained edge. This verifies ordinary coverage, including ignored contacts. At an unsupported nonleaf or unprotected blocked leaf serving as a possible target, the target payment rule is unchanged, regardless of whether that leaf's own contact was assigned. It covers an incoming request by the permanent payment, the active incoming payment or the bipartite vertex cover. A leaf itself is never a flexible receiver, because it is active. All flexible payments, unexposed cancellations and wait corrections therefore work as in the packed argument. For the enlarged head graph use the actual dropped bases and the two extra edges for each outstanding waiting obligation exactly as there.

Before the provisional charges and marks, the row's cost relative to the initial allowances is bounded by

$$
1+N_i+B_i+s_i+z_i-A_i=1+c_i+z_i-P_i+o_i.
$$

If $m_i^0=0$, keep all bases of this row and omit its spoke, active-leg purchases, provisional and mark charges, and direct charges. Omit also the $P_i$ allowances at permanent displacements in this row. Buy the $c_i$ listed centers and one leg per isolated pair. The resulting contribution is $c_i+z_i-P_i$. This saves at least one. The ordinary coverage check from the base cover applies, with still more unblocked payments in this cover. The [special-row argument](paired.md#5-two-covers) still protects alternates in other rows when a permanent displacement payment disappears. In particular permanent target purchases persist, including the common-leg substitutions. A permanently displaced leaf is at an ordinary permanent target or a promoted waiting target. At a promoted waiting target a joint payment buys the incoming leg of that displacement, and the only alternate that relied on that particular request uses this very leg. A different request at this tip either has a separate unblocked payment or the original permanent target payment. The same check applies to a permanently displaced center.

Write $k$ for the number of live rows and $j$ for the number with $m_i^0=0$. Use $C,Z,m$ for the sums of $c_i,z_i,m_i$ respectively. Since $\sum P_i=p-g$ and $\sum o_i=p+w$, the spoke and base bounds, respectively, are

$$
2q-D+r+k+p+g+l+w+C+Z-j+\tau(J)
$$

and

$$
2q-D-r-p+g-l-w+2m-k-C-Z+j.
$$

## 5. Comparison

In addition to the earlier sponsoring exchanges use each protected contact at an unlisted reserved center in a live row in place of that center's native. Its blocked protected leaf is listed, since a permanently displaced protected leaf would have a listed center. Neither endpoint can be used in a competing ordinary match. The blocked leaf is never a target, and the unlisted center is not displaced. Distinct such contacts have distinct assigned labels, also disjoint from the matching and sponsoring labels. The comparison includes all $m$ ordinary matches selected above. An exchanged unlisted center provides exactly one freed base, just as an ordinary sponsor does. The nonleaf steps, their distinct targets and the waiting correction edges satisfy all the conditions of [the packed comparison](packed.md#4-the-enlarged-graph). Thus there is a simultaneous packing of size $q-D+g+m+\nu(J)$ in $F$.

Adding the two cover bounds and using this packing gives

$$
2\tau(F+xU)\le4q-2D+2g+2m+\tau(J)\le4q+\tau(J)-2\nu(J).
$$

This proves Theorem 1. $\square$

## 6. Checks and scope

Run the following in this directory with Python 3.10 or later, assertions enabled, and [the shared rank routine](../local/rebuild.py) in place.

~~~sh
python3 -B retire.py | diff -u retire.txt -
~~~

An empty difference reproduces [the outcomes](retire.txt). The [checker](retire.py) checks the ranks and hypotheses, constructs both covers and the simultaneous packing, and checks all their edges. It repeats the previous regression tests. The last seven examples add the following features.

* Ranks 15 and 19 have one and two opposite active-leg obstructions, respectively. At rank 19 the two retired leaves share one unlisted center, exchanged just once.
* Rank nine uses the independent paired reviewer's example with native $abR,ahS,akP,cbD,ckE,bhT,acT,hfW,fgX$. The other internal witness at $abR$ is $aRP$. The protected leaf $ahS$ keeps its base, since paying $bT$ alone would miss $ahT$ if $ah$ dropped. The two covers have size 16.
* A displaced leaf takes protection simultaneously with the promotion of its step. Another graph permits a retired blocked leaf as a target, displacing a second retired leaf.
* Two graphs have different contacts competing for label $UV$. In one order, the bypassed blocked leaf $akU$ has an undisturbed center $alV$, because a different owner $dhV$ guards that tip. The last fixture also exercises a different reservation at the same center.

These computations are checks of specific graphs. The argument retains the other local tests and may still require a private starter for a paired leaf. It does not settle unrestricted matching transfer or Tuza's conjecture.

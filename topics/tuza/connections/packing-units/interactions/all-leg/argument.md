# Proof by complementary choices

We use the [hypotheses and notation of the theorem](README.md). Color unpacked edges red. A member of the packing is called an owner. Write $v:zt[x]$ or `vztx` for the owner with apex $v$, legs directed from $v$ to $z,t$, base $zt$, and chosen page $xzt$. The page has two red edges $xz,xt$. Its tip is $x$ and the hinge is $vx$. Each hinge is a leg by hypothesis. Tips are chosen once for the entire proof.

## From arbitrary triangles to contacts

Buy every base in both covers. Each owner points to the unique owner of its hinge. Call a two-cycle a reciprocal pair. Its two owners have the same apex, since the two packed triangles already share the first apex and cannot share another vertex. Write the sides as $a:zb[x]$ and $a:xc[z]$. The central legs are $az,ax$ and the fringes are $ab,ac$. Call the fourth edge $bc$ live if it is red or a leg, and dead if absent or a base.

For every unpaired owner buy its hinge in both covers. Call these edges compulsory. For each pair spend two payments in each cover. We may select a side, which buys both of that owner's legs. If the fourth edge is dead, we may instead buy both central legs. Every triangle using one leg from each side is met by any of these choices. Indeed the only possible escape when we buy the two central legs uses $ab,ac$ together, and the fourth edge then settles it.

A triangle missed so far must use two or three legs from different owners. Otherwise it would be an all-red triangle increasing the packing, a page on a leg, or an owner already hit by a base. If its red edge occurs on the chosen page of a contributing owner, then the other leg of the triangle must be that owner's hinge. This is covered by the compulsory or pair rule. In all other cases remove the contributing owners and insert their pages together with the triangle. Maximality of the packing size forces two of these pages to share an edge.

The two owners share just one vertex. If both use it on their bases, the edge from it to either tip is red. Neither tip can then be another vertex of the other owner. The pages can intersect in an edge only if their tips agree. If just one uses the vertex on its base, that tip cannot belong to the other owner, and the shared vertex is absent from the other page. The intersection is too small. If both use it as apex, each tip must lie on the other base. The pair is reciprocal and was already handled.

We have thus reduced every possible escape to a **contact** with two legs pointing to the same head $z$ and having equal page tips. Two distinct heads of indegree two are impossible on three edges. Write the owners as $v:zt[x]$ and $s:zd[x]$. All six letters are distinct. Their connector $sv$ is red or a leg. In the latter case label the owners so the connector points from $s$ to $v$. Discard any contact containing a compulsory edge. All references to contacts below mean the ones left by this filter, independent of any subsequent pair choices.

## Local data

The [atlas](atlas.txt) lists necessary cases for a contact. Each line starts with 1 for a red connector and 0 for a leg. The next two words are the head owners. If present the connector owner comes next, then the owners of the two hinges and one further layer, always reusing existing owners. Rows are numbered from 1. In red cases put a hinge owned at the original apex first if only one hinge has that property. Other equivalent orientations may remain. Count each actual contact once.

M denotes a central leg, L a fringe. For an unpaired owner whose hinge is central in a pair call the owner O if its apex is the apex of that pair, I if its tip is the apex of that pair. These four symbols suffice for the following rules. Every pair supplying a head leg has dead fourth edge. This and the other finite implications are justified in the last section.

| Rows | Action |
| --- | --- |
| 7, 20 | Mandate the connector's side. |
| 27, 28, 33, 34 | The central connector stays paid. |
| 4, 5, 21–26, 35–40 | At least one central head stays paid in each cover. |
| 1, 3, 8–19 | One O head and one L head. Request the L side subject to the connector test below. |
| 2, 6, 29, 30, 32 | Use two charges. |
| 31 | Impossible on extending the hinges. |

## Rules for the pairs

1. A mandate selects that side in both covers. In rows 7 and 20 the connector's side is $s:va[b]$, paired with $s:xb[a]$. Its fourth edge $vx$ is a leg. The opposite side has no possible mandate. In particular this rule is consistent.
2. In the O–L rows request the side containing the fringe at the head. If the connector is central, make this request only when the opposite side of the connector's pair has a mandate. Requests are determined before making any optional selections.
3. For an unmandated pair with live fourth edge select its two sides in different covers. No requested side can occur here, because a requested side provides a head leg.
4. For every pair with dead fourth edge use a single global linear order on vertices. Assign a requested side to cover zero if its central leg ends earlier than the other central leg and to cover one otherwise. Reverse the assignment for the entire pair if **any** request at either side has a fringe connector directed out of the pair's apex. This special request is precisely row 9. In each cover select the assigned side if present. If there is none, buy both central legs.

The comparison always gives the two sides opposite indices, even when a side has several requests. A dead pair loses a central leg only on selecting the opposite side in response to a request. A mandate requires a live fourth edge.

## Why the switches fit together

The central connectors in rows 27, 28, 33 and 34 have dead fourth and no opposite request. For the rows relying on central heads the local check tries placing a selection opposite every central head simultaneously. It permits this only at row 22. There the two heads are $vz,sz$, and the opposite selections compare the central endpoints $x$ and $z$ in both pairs. At $s$ the selection requires a special request. At $v$ the request uses an inward connector, which may itself be paired. No special request can occur on that same side, since it too could have been used in the simultaneous test. Nor can one occur on the opposite side, by the row 9 test against an inward request. Therefore just the pair at $s$ reverses the common comparison. The two losses occur in different covers.

Every O–L contact is hit in at least one cover. This follows from its request unless the central connector test suppressed it. In that case the central connector is purchased at least once. A live pair selects each side once unless mandated, and a dead pair can drop a central leg at most once. The only mandate that would drop the connector in both covers would have triggered the request.

## Sharing the payments

We will use certain unpaired owners for charges. For every use below the local check proves that the hinge of the charged owner is a central leg in a pair with dead fourth edge and cannot be dropped by any request. That hinge is already paid in both covers. The two spare payments can be indexed by the two legs of the charged owner, one slot per leg across both covers. A slot can buy any leg. Several charges to the same slot must ask for the same purchase in the same cover.

* An O–L contact needs at most one extra payment. Charge it to the O head leg in the missing cover and buy that leg.
* In row 6 use one I head leg in cover zero and the other in cover one. Buy the leg used for each charge. Its owner's hinge points to an owner with apex $x$ whose tip determines the other apex of the contact. Thus that slot determines the contact.
* In rows 2, 29, 30 and 32 put the O head on the left at $v$, interchanging $v,s$ and $t,d$ in the last three rows. Charge the O head leg $vz$ and buy it in cover zero. This O slot determines the owner of $vx$ and its tip $d$. Since the other head owner has base $zd$, that owner and the contact are unique. The same reasoning applies to every O–L charge. Thus no O slot is used for two different primary charges.

Here are the local words after reorienting the last three rows and adding the necessary further layer. In all four cases the head owners are `vztx szdx`.

| Row | Other words | Slot for cover one | Purchase |
| --- | --- | --- | --- |
| 2 | `vxad xsbv vdcx` | $xs$ | $sz$ |
| 29 | `vsab xscb vxed vbfa bxgd vdhx bdix` | $xs$ | $sz$ |
| 30 | `vsab xscb vxed vbfa xbga vdhx xaib` | $xs$ | $sz$ |
| 32 | `vsab xscb vxed vbfc xbgc vdhx vcib` | $vs$ | $vs$ |

In rows 2 and 29 the owner of $xs$ is I. Its hinge owner's tip $d$ determines the leg $sd$ of $s:zd[x]$. That leg fixes its owner and hence the purchase $sz$. In row 30 the owner of $xs$ is O. The owner of its hinge $xb$ has tip $a$, fixing base $sa$ and its apex $v$. Now $vx$ determines $d$ and again $sd$ fixes $sz$. The I and O cases cannot share a slot. All three $xs$ slots are compulsory hinges of unpaired head owners and so cannot appear on relevant contacts as primary slots or as the connector slot of row 32.

In row 32 the connector owner $v:sa[b]$ is O and its slot at $s$ pays the connector itself. A primary charge here would need the owner with base $sc$ since the owner of $vb$ has tip $c$. But that owner is $x:sc[b]$. The resulting connector $vx$ is the compulsory hinge of $v:zt[x]$. That contact was discarded. The slot can therefore receive only repeated charges buying the same leg in cover one.

Let $D$ count pairs, $U$ unpaired owners and $S$ distinct unpaired owners used in the charging rules. The number of payments after buying the bases, summed over both covers, is at most

$$
4D+2(U-S)+2S=2k.
$$

The pair payments already buy all $S$ hinges. At most two additional payments per such owner suffice by the slot check. The cheaper cover proves the theorem.

## Why the finite verification suffices

Here are the reduction and the specific conclusions checked by [the first program](verify.py). It is enough to rule out certain local configurations. The program never infers that a surviving configuration extends to a whole graph.

* **Adding an owner.** If a required leg already belongs to an exposed owner, its orientation and chosen page are fixed. Otherwise try both orientations consistent with any specified apex, every third vertex and every allowed tip. At each vertex choice use each old label and a single new one. This includes every possible identification up to renaming since later steps can reuse the new name. A forced tip is reserved before choosing the third vertex.
* **Safe rejection.** The function `valid` rejects two owners using a packed edge twice, an incompatible edge color or a hinge forced to be a base. Two red edges cannot complete a red triangle, a page on a leg or a page on an as yet unassigned hinge, which must be a leg. For the last rejection test, suppose $j$ owners are exposed. The search `improves` rechecks any witness consisting of $j+1$ edge-disjoint triangles using only their packed edges and known red edges. The untouched owners would complete a larger packing. A missed witness would only retain more cases.
* **Closure.** Starting at the two head owners, `atlas` exposes the connector when packed, both required hinge owners and the owner of every hinge of the resulting list. The only symmetry cuts are orienting the connector and ordering the mixed red cases as described above. The resulting list is compared with the 40 rows. A further layer at rows 29–32 gives respectively the appended words `btix`, `xaib`, none and `scib` in the original orientation. The fourth-edge tests try red and every ownership as a leg. They prove deadness for all 38 paired head occurrences and all the pairs used to fund charges.
* **Testing a loss.** To drop a central leg of a dead pair we must select its opposite side. The function `possible` tries all ways its fringe can occur at a requested head. The other apex cannot be the pair apex, the head, the tip, or the side's central endpoint. The last would use an existing leg as connector, in the same side supplying the head, which is impossible. The program tries red and every leg as the connector, exposing its hinge owner. When that connector is central, `eligible` requires a possible mandate on the opposite side of its pair.
* **Testing a mandate.** In rows 7 and 20 the fringe of the chosen side joins the two apices and the other fringe ends at their common tip. Thus `mandates` need only try the common head. It must lie outside the connector owner and differ from the tip. Expose both head owners and the owner of the remaining hinge. These tests also allow extra patterns. A known compulsory edge can discard a placement only if it meets a contact required to survive. Its owner and the owner of its hinge have then both been exposed, so no extension can undo that conclusion.
* **Combining losses.** The checker keeps the previously exposed words and red edges while placing each additional request, including all possible overlaps. It may test the existence of separate mandates independently, a relaxation. It completes one further layer before concluding that simultaneous requests or dropped payments are impossible. The row 9 opposite-side test rules out every inward request there. The head test leaves 18 placements at row 22, each with the directions and special request specified above. Four rigid connectors, the two mandate rows and 24 funding positions pass their respective tests.

The [second computation](review/review.md) starts from the definitions and joins independently generated cases. The two computations use different searches for packing improvements and different ways of matching requests.

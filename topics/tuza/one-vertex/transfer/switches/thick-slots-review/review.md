# Independent review of the single-exposure forest argument

Agent-assisted mathematical review, 29 December 2026 UTC. This review concerns the proposed conditional matching transfer in [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked the communicated argument using [propagation](../adjacent/propagation.md) and [the path test](../adjacent/paths.md). No Lean or Rocq proof was checked.

**Verdict.** The argument passes with the scope and accounting specified below. It proves $`\tau(F+xU)\le 2q`$ under the transfer hypotheses and the stated single-exposure assumption. It does not settle the unrestricted transfer or Tuza's conjecture. Start with the base purchases, allowing the safe spoke switch for a one-label witness.

Use the original thin incidence components throughout. In each surplus tree admitting an untagged gain, require that at least one such gain uses at most one leg opposite a thick leg. Other gains of this tree may have two opposite legs. I used the no-head-triangle condition, the rank equalities and the consequences of the propagation lemma. Those consequences hold in particular when the head graph has girth at least six. I use “slot” for a thick owner, recording its thick leg, opposite leg and tip.

## Forest and packing check

A weak gain on $`k`$ labels has exactly two leg occurrences outside the thin owners, counting repeats. Indeed its $`k-1`$ path owners each supply two distinct legs. The two outside occurrences may be free, thick or opposite. A repeated outside leg must be thick, since free and opposite legs can only occur on matching contacts. Thus a weak gain using at most one thick-leg occurrence is a gain. An untagged gain using no opposite would replace $`k-1`$ native triangles by $`k`$ contacts without touching any other packed leg, contradicting $`\nu(F)=q`$.

Choose one allowed gain in each initial tree. It uses exactly one opposite, so associate its slot to that root. At growth steps, a chosen child gain uses the thick leg of one already associated slot and one more opposite. A contact on a slot's opposite uses the unique matching label at the tip. This label belongs to the newly processed tree. Distinct nodes of the forest have distinct associated tips because their original trees have disjoint label sets. In particular a child always contributes a fresh slot. The procedure terminates because it processes a previously unprocessed tree at each step.

Call the thick legs of all associated slots unpaid. Pay every other thick leg. This description refers to the final set after the growth process. During growth, test a potential child against the then-current associated set. A remaining tree has no untagged gain and hence no untagged weak gain.

A remaining gain using just one unpaid leg, no paid leg and no opposite would augment the full packing. Take the path from the root to the node of that unpaid leg. If it has $`d`$ nodes, the $`d`$ chosen gains and the remaining gain collectively give $`d+1`$ extra contacts relative to the thin owners replaced. Removing the $`d`$ associated thick owners suffices. Each removed thick owner supplies its opposite to its own node's gain and its thick leg to the next gain. Distinct gain trees have disjoint thin owners and labels. Shared free legs are impossible because only matching contacts use them. These replacements have no conflicts. The same count on two disjoint root paths rules out an ending gain using unpaid legs at two different roots. Such a gain is genuine because the two thick legs are distinct.

A remaining weak gain avoiding all paid legs thus has exactly two unpaid occurrences, both at the same root. One occurrence with an opposite would have allowed further growth, and one with a free leg was just excluded. The remaining two occurrences may be the same physical leg. They are used as witnesses for the cover only.

## Forced labels, including several roots in one tree

Consider a child gain at its incoming thick leg, or a remaining witness at an unpaid leg. If this leg is $`aR`$, the matching label at $`R`$ belongs to a different processed tree. The label $`RS`$ of the choice here must be ordinary. Every choice on $`RS`$ uses a packed leg at $`R`$. It cannot be opposite. A thin owner there would have degree two in this original surplus tree. It would put the matching label at $`R`$ in this same tree, a contradiction. Thus **every** choice on $`RS`$ uses a thick leg at $`R`$. After deleting choices using paid thick legs, only $`aR`$ can serve. Its head determines the choice uniquely. Paying $`aR`$ later eliminates every surviving choice on the label.

At a witness on a positive-length path the two endpoint labels are distinct, even in the repeated-leg case. For a singleton witness, the two legs are distinct and at the same head. Both tips have their matching labels elsewhere. In fact no original choice on this ordinary label can involve a thin owner, so the label is isolated.

Choose one witness per obstructed root. In a given remaining tree, distinct chosen witnesses have disjoint endpoint label sets. Otherwise the common label would have the same unique surviving choice for both witnesses. The unpaid thick leg used there by the first would also occur in the second. Each entire witness uses unpaid legs from just one root, a contradiction. Incoming labels of children belong to distinct processed trees and cannot collide with any final witness label.

## Complete cost count

Let $`p`$ count processed trees, $`s`$ thin owners and $`t`$ thick owners. Apart from the $`q`$ initial owner purchases, reserve $`t-p`$ units for the unassociated thick legs. Reserve the thin budget and one additional unit for each processed tree. This totals $`q+(t-p)+s+p=2q`$.

For every obstructed root buy the thick legs of all slots in its forest component. If its chosen witness has one label, switch at the common head of the witness's two distinct slots. The switch costs one spoke beyond the initial owner purchases and removes both leg charges. Slots of different forest components are distinct, so these one-unit discounts add even if multiple witnesses share a head. Switch all thick owners at each chosen head, as required by propagation.

Let $`b_1,b_2`$ count roots with one-label and two-label witnesses, respectively. Let $`c`$ count all processed nodes in their components. The buyback costs at most $`c-b_1`$. In the $`c-b_1-b_2`$ nonroot processed trees of those components, skip the forced incoming label and buy all other labels. Buy all labels in the other processed trees. If $`d`$ distinct remaining trees host the selected witnesses, skip all their forced labels and purchase all their other labels. Relative to the reserved thin budget this saves $`b_1+2b_2-d`$ units there. Since $`d\le b_1+b_2`$, the combined savings are

$$
(c-b_1-b_2)+(b_1+2b_2-d)=c+b_2-d\ge c-b_1.
$$

All other remaining trees have no weak gain after deletion of choices using the purchased thick legs. Any such gain would have been an original witness for an obstructed root, whose slots have all been bought. Apply Lemma 1 of the path test to these trees. Components with at most as many labels as thin owners can simply buy all their labels. This covers every contact, and propagation covers triangles on any switched bases. The count proves the conditional transfer.

## Targeted tests

Run the following command here with Python 3.10 or later and assertions enabled.

```sh
python3 -B stress.py
```

The [checker](stress.py) builds actual graphs. It enumerates every triangle, checks girth and absence of alternate tips on the bases, reconstructs the original thin trees and weak gains, and checks every triangle against the constructed cover. The tests have no unassociated slots. They exercise distinct and repeated endpoint legs, roots without obstructions, multiple witnessed roots in the same tree and the common-head singleton switch. The tests illustrate these cases. The mathematical argument handles the other cases, including additional paid legs and nonunique choices before their deletion.

Each component starts with one free leg, a root slot and possibly a chain of children. A bridge joining two witness trees introduces fresh owners at one new head and matching contacts on that head. In $`F`$ every bridge contact can be replaced by one native bridge owner using one of its occupied packed legs. These replacements are disjoint because each bridge owner has a private second head and the original contacts were disjoint. Removing the bridge owners leaves the original parts, each with two legs per owner and just one free leg. Every remaining triangle takes two legs in one part, proving the rank bound in $`F`$. In $`(F-M)+xU`$ every ordinary contact blocks the exterior realizations of two bases with a common head. Only one of these bases can be packed at $`x`$. Edge-disjoint ordinary contacts charge disjoint pairs of bases because on each owner only one leg can be used by ordinary contacts. This proves the other rank bound. The native packing gives equality in all required graphs.

The code uses `s` for a singleton witness, `p` for a positive-length witness with two distinct legs, `w` for a repeated-leg weak witness, and `o` for an unobstructed branch. All `p` and `w` witnesses in one test share a remaining tree.

| Test | $`q`$ | Processed trees | Remaining trees | Skipped labels | Cover size |
|---|---:|---:|---:|---:|---:|
| s | 15 | 4 | 1 | 4 | 30 |
| p | 13 | 3 | 1 | 4 | 26 |
| w | 9 | 1 | 1 | 2 | 18 |
| o | 7 | 2 | 0 | 0 | 14 |
| pw | 24 | 4 | 1 | 6 | 47 |
| ppp | 43 | 9 | 1 | 12 | 84 |
| www | 31 | 3 | 1 | 6 | 60 |
| sppwwso | 87 | 18 | 3 | 20 | 171 |

The SHA-256 digests of the supporting drafts read for this review follow.

```text
cf0dd8e5bf172c78bf04e90bb4b6ce1ca29bcfdbcfa861d0f9c87e393539e83b  propagation.md
050534e57881d023bf0848008394ee2755262af5a1958e6b4d908fbe145547a5  paths.md
```

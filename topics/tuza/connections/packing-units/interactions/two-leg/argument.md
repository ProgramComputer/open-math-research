# Paying for mixed hinges

## Reduction

Let $P$ be a maximum edge-disjoint packing of $k$ triangles in a finite simple graph. Each member, called an owner, has at least one page, a triangle using just one packed edge. All its pages use the same edge, called its base. Call unpacked edges red. Fix any one page per owner. The notation $v:zt[x]$ or `vztx` means that $vzt$ is the owner, $zt$ its base, and $xzt$ its page. Its legs point from $v$ to $z,t$. Its hinge $vx$ cannot be red since $xz$ is red and $vz$ would acquire a page. The hinge may be absent or a base. Call such an owner free. Every other owner points to the owner of its leg hinge.

Use two covers, buying all bases in each. An unpaired owner pointing to another buys its hinge in both covers. Call that leg compulsory. The remaining arrows belong to reciprocal pairs, whose form and options follow from [the pair argument](../all-leg/argument.md). In $a:zb[x],a:xc[z]$ the central legs are $az,ax$ and the fringes are $ab,ac$. If $bc$ is red or a leg the fourth edge is live. Otherwise it is dead. For two payments per pair we can buy both legs of one side, or in the dead case both central legs. Each option meets every triangle using a leg from both sides.

There is no red triangle since it would enlarge $P$. A triangle using just one packed edge is a page and is covered. Consider a triangle with two legs and a red connector. If a chosen page on one of its leg owners uses this red edge, the other leg is that owner's hinge. It is covered by the compulsory or pair rule. Otherwise replace both owners by their chosen pages and the triangle. The packing would increase unless the pages meet in an edge. The argument with the shared vertex in [the all-leg proof](../all-leg/argument.md) uses only the pages, not the existence of a leg hinge. It gives either a reciprocal pair, already handled, or a common head $z$ with owners

$$
v:zt[x],\qquad s:zd[x]
$$

and red connector $sv$. The six letters are distinct. Call such a triangle a contact, and consider only contacts with no compulsory edge. Use each actual contact once.

## Fifteen local possibilities

Refer to the numbered rows of [the check](check.log). We explain completeness at the end. N denotes a free head owner. M and L denote central and fringe legs of a pair. For the other unpaired head owners use the following classes.

| Target of the arrow | Same apex as the head owner | Opposite apex |
| --- | --- | --- |
| Free owner | A | B |
| Central leg of a reciprocal pair | O | I |

The remaining letter u denotes an unpaired owner pointing to a nonfree unpaired owner. It occurs in just three rows.

Request a side of a pair whenever its fringe occurs at the head of a contact. In a live pair buy opposite sides in opposite covers. In a dead pair assign its two sides different cover indices. Select each requested side in its assigned cover and buy both central legs when there is no selection. Thus every participating fringe is paid at least once, and every central leg is paid at least once.

Three tests govern the central legs.

* At MM in row 13 the two pairs cannot both be live. If one is live, the other is dead and its opposite side cannot be requested. If both are dead, the two opposite sides cannot both be requested. Thus the contact is met twice.
* At Mu in row 14 the central leg comes from a dead pair with no opposite request. It stays paid twice.
* Each unpaired owner used below whose hinge lands on a central leg points into a dead pair with no request opposite that leg. The pair therefore pays this hinge in both covers.

## Spending a duplicate payment

For every leg pointed to by unpaired owners, keep one payer unless the pair rule already guarantees that leg twice by the third test. When a payer must be kept, prefer an owner whose apex is the apex of the owner of the leg. This preference applies in particular when the target is free. All other payers at that leg have two spare payments over the two covers. We may ignore any savings not used below.

A free owner also has two spare payments. Each owner with two spare payments has two slots, one per leg. Each slot can buy **one** edge in **one** cover. When the same slot is used more than once the purchase and the cover must be identical.

We first specify one charge per incidence of an unpaired head leg, except in rows 13 and 14 which are already settled. For an O or I head charge its owner's own slot on the head leg. For A or B use its own slot if it is a spare payer. If it is the kept payer, delegate this incidence to the slot indexed by its hinge on the target free owner. For N use the slot of the head leg on that very owner. Each of these charges buys the head leg, in a cover specified below.

These are unique demands per incident leg of an A, B, O or I head owner. For A or O the tip $d$ of the owner of its hinge $vx$ determines the opposite base $zd$ and hence the whole contact. For B or I the tip of the hinge owner determines the other apex. The words in [the table](check.log) verify both statements.

For the u head in rows 9 and 10 there is a separate charge. The first head owner and $E=x:sb[v]$ both point to $vx$. In row 9 the first has the preferred apex and in row 10 the pair already pays $vx$. In either case $E$ is spare. Use its slot at $s$ to buy $sz$ in cover one. The hinge owner at $vx$ has tip $d$, so $sd$ determines the opposite owner and the leg $sz$ to buy. The assigned slot $xs$ is itself compulsory, paid by the second head owner. It can never also be charged as a head. In row 9 the primary A owner may or may not be the particular preferred payer if several have its apex. Both rules still work.

## Sharing at a free owner

A slot on $v:xa[d]$ indexed by $vx$ has three possible kinds of use. The letter in parentheses is used in the local test.

1. Direct (D). A contact uses $vx$ as its head leg.
2. Forward (O). The kept payer $v:zt[x]$ delegates to $vx$. By the A rule its partner has base $zd$.
3. Reverse (I). The kept payer $x:zt[v]$ delegates to $vx$. By the B rule the partner has apex $d$ and tip $v$. This partner is free since its hinge is $dv$.

The letters O and I in this local test describe directions of delegation only. The head classes of the delegating owners are A and B, respectively. Each slot uses at most one kind. In particular a compulsory leg cannot be a direct head. A slot is active if it has a charge, before any of the following erasures.

The local test gives two facts.

* If both slots are active and a slot has two distinct contacts, both slots must be reverse.
* In that exceptional case take the two contacts of one reverse payer. They have different free partners, since each partner can share only one vertex with that payer. At least one partner has its **other** slot inactive.

These statements suffice. When only a direct slot is active at a free owner, buy its leg in both covers and erase every contact hit twice that way. This spends both slots of that owner. When only a delegated slot is active, its one payer can have at most two contacts, one per head leg. Give them one slot each. When both slots were active, a repeated charge was possible only in the reverse case, and at least one of its two contacts was erased by a direct payment just made. Thus every remaining free-owner charge has its own slot.

For each surviving contact with an L or M head, the paired head leg covers at least one index. Use the other charge in the missing cover, if needed. Each contact with two unpaired heads has two charges. Give them opposite cover indices, respecting the prescription in rows 9 and 10. Distinct head charges now use distinct slots. The only possible reuse buys the very same $sz$ in cover one. Every contact is met twice. The sum of purchases after bases is at most two per owner across both covers, so the cheaper cover uses at most $k$ legs. Pair and compulsory purchases are retained throughout. This proves the [stated conclusions](README.md).

## Local proof and exact tests

In [the program](check.py) a partial system has exposed owners $P$, extra red edges $R$ and a set $F$ of hinges declared to be absent or bases. On a forced leg we reuse the old owner if there is one. Otherwise we try each permitted orientation, third vertex and tip. Each new choice uses all previous labels and one fresh label, sufficient up to renaming. Fixed vertices, including any prescribed tip, are reserved before filling the arbitrary positions.

We reject a repeated packed edge, a violation of the declared colors or an edge of $F$ used as a leg. A hinge cannot be red, but a hinge in $F$ can have a common red neighbor. We test for such neighbors only on red edges and exposed legs, which forbid them by maximality or by the base condition. The [packing search](../all-leg/verify.py) rechecks every improvement used to reject a branch. A packing of size $j+1$ using only the edges of $j$ exposed owners and known red edges is impossible since all other owners could be kept.

* **Table.** Expose the two hinges, allowing the free choice explicitly. Put a free owner first if exactly one head owner is free. With two leg hinges put the same-apex choice first in a mixed orientation. Then expose one further layer of hinges. Remove contacts containing an already certain compulsory edge. This gives [the 15 rows](check.log), with any outstanding hinge not needed by the classification left undecided. An unpaired status is used for pruning only once its target and the tip chosen by that target are known.
* **Losses.** To test a live fourth edge, try red and every owner of that edge as a leg. A requested fringe determines the head and tip. Try each other apex, require the red connector and a head owner at that apex with the prescribed tip. Keep all already placed contacts compulsory-free. When both central legs are threatened, place the second request on top of each possible first one. The tests in `check_atlas` verify the three central-leg assertions.
* **Slots.** Start from $v:xa[d]$ with free hinge $vd$. For a direct use try all other apices at the head $x$. For a forward use try all heads $z$, payers $v:zt[x]$ and partners at $z$ with $d$ in their base. For a reverse use try all heads $z$, payers $x:zt[v]$ and partners at $z$ with apex $d$ and tip $v$. In the last two cases $z$ cannot equal $d$ since $vd$ is no leg and a partner cannot have its own apex as head. Perform the same choices at $a$, respecting all previous owners. A repeated delegation must use the same payer on another contact. The test allows extra placements because it need not enforce the preference among all incoming arrows.
* **Reverse exception.** Try two reverse uses at $x$ plus one at $a$. There are eight placements. For each one, try all three possible uses on the other slot of the first direct partner and then on that of the second, keeping the earlier choices. None survive. The check permits more uses than the actual rule, so absence also holds under the rule.

The two-slot checks are local necessary tests independent of the order of the graph. No assumed upper bound on the size of a connected component enters the argument.

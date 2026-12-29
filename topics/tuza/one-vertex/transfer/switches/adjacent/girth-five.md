# A girth-five repair for the branch argument

Reviewed partial result for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. No Lean or Rocq verification.

Use the [propagation setup](propagation.md) and the [branch argument](../branches/branches.md). Keep the three rank hypotheses and the maximum packing with two heads per member. Assume only that the graph on the heads has girth at least five.

**Proposition.** The transfer bound $`\tau(F+xU)\le 2q`$ still holds.

The difference between a contact at a leg and a label propagated to that leg is essential. The stronger claim that distinct labels cannot propagate onto opposite legs is false at girth five. What matters for the packing and payment argument is the following weaker assertion.

**Local lemma.** No label reaches a free leg. If $`aT`$ in an owner $`acT`$ lies on an ordinary contact with label $`L`$, then every label reaching $`cT`$ equals $`L`$.

*Proof.* The free-leg argument in the propagation lemma uses only the exclusion of head triangles and four-cycles. For the second assertion suppose a distinct label reaches $`cT`$. Use the zero-step path from $`L`$ at $`aT`$, whose partner owner is $`ahS`$ with $`h\ne c`$. Use the shortest path of the other label at $`c`$ ending at $`cT`$, as in the propagation lemma. The first side uses only heads $`a,h`$. The other uses $`c`$, neighbors of $`c`$ distinct from $`a`$, and auxiliary heads at distance two, each reached without using $`ca`$. Any shared head gives an $`a`$ to $`c`$ walk of length at most three avoiding $`ac`$, impossible by the girth assumption. The two exchanges therefore have disjoint head sets. Their only exterior edges are the distinct ordinary labels. Removing $`acT`$ once releases both terminal legs. On the zero-step side replace the partner by the contact and $`xah`$. On the other side use the shifts, ordinary contact and spoke replacements from the propagation lemma. The two gains of one less the shared removal increase the packing by one in $`(F-M)+xU`$. This is impossible. $`\square`$

As before a leg is thick if at least two distinct labels reach it. Partition owners into three types.

- A thin owner has neither leg thick. It sees at most one actual ordinary contact label. Each of its legs separately has at most one, and any pair of opposite ordinary contacts have equal labels by the local lemma.
- A slot has exactly one thick leg. This is its front. Its back has no ordinary contact by the local lemma applied to any putative contact at the back. It does not matter whether some label reached the back by propagation.
- A double owner has two thick legs. Neither leg has an ordinary contact by the same argument.

Reserve two purchases for each double owner, and omit every contact touching such an owner from the incidence construction. The incidence construction simply treats these contacts as absent choices. Discard a label vertex if no contact on it remains, but retain all remaining choices even if another contact on their label was discarded. Do not delete graph edges or change the propagated marks. In particular the three graphs and their ranks have not changed. Every omitted contact lies on the matching label at the tip of a double owner. There is at most one such label per owner.

Apply the branch argument to the remaining contacts, using exactly the slots and thin owners in the first two classes. Retain every ordinary contact on a slot front. Its other leg is thin or another slot front. The incidence proof uses only the actual bounds just checked. At a forced label the only unignored ordinary choices have legs on thin owners or slot fronts. Any gain removes thin owners along its paths, and the branch comparison also removes specified slots. Neither removal can involve a double owner. The only new triangles in this packing comparison are retained contacts. They have just one head and so cannot use a double owner’s base. They cannot use either leg of a double owner either, precisely because all such contacts were discarded. Thus the augmentation starts with the full packing and leaves the double owners in place. The comparison therefore uses the original $`q`$. Let $`Y`$ be the heads at which this argument buys spokes and switches fronts.

Finally, for each double owner $`acT`$ use its two reserved purchases as follows.

- If neither head lies in $`Y`$, buy $`ac`$ and the matching label at $`T`$ if present.
- If just one head lies in $`Y`$, buy its leg at $`T`$ and the matching label at $`T`$ if present.
- If both heads lie in $`Y`$, buy both legs at $`T`$. These meet the matching contacts on either leg, so no matching label is needed for this owner. Both spokes were already purchased. Each alternate on $`ac`$ has a thick leg at each of its two heads, so both of its legs are now paid.

These payments meet every omitted contact, even if one such contact touches two double owners. Every thick leg whose head is in $`Y`$ is now paid, both at double owners and at slots. For each unpaid base the selected head gives a purchased spoke and a thick leg. Every alternate has a thick leg at that same head by forward propagation, so it too is hit. All other bases are paid. There are no head triangles. Writing $`s,t,d`$ for the numbers of thin owners, slots and double owners, the branch proof spends at most $`2(s+t)`$ for the first two classes, including spokes and all residual contact costs. The $`2d`$ reserved purchases make the total at most $`2q`$. $`\square`$

**Local form.** The graph on the heads may have four-cycles if none contains a head of an ordinary contact. Keep the triangle-free assumption. Indeed, a repeated auxiliary head creates a four-cycle through the row carrying the initial ordinary contact. In the zero-step comparison, any shared head would give a short cycle containing the base and hence a head of an ordinary contact. These are the only uses of the four-cycle exclusion.

The three local properties used here do not assert that opposite thin legs receive identical propagated labels. They do not rule out both legs becoming thick. At girth five both stronger assertions can fail.

## Exact boundary check

The [small checker](double-test.py) starts with the [girth-five obstruction](../adjacent-review/propagation-review.md) and doubles the supplying ordinary contacts. It uses

$$
acT,\ abP,\ afQ,\ bdQ,\ ceV,\ deT,\ ahS,\ cjW,\ akY,\ clZ
$$

as owners and adds $`fT,PS,PY,VW,VZ`$. The opposite legs $`aT,cT`$ now both become thick. The graph on the heads has the same five-cycle $`abdeca`$. In the first variant there is no matching. Next, add $`TU`$ and either $`aU`$ or $`cU`$. Finally, add $`TU`$ and two further owners $`aiU,cmU`$, creating an alternate $`acU`$ with both legs packed and matching contacts on both legs of $`acT`$. In all variants $`x`$ is adjacent exactly to the heads.

Use Python 3.10 or later with assertions enabled.

~~~sh
python3 -B double-test.py
~~~

The checker asserts the four exact packing numbers for each variant by branching on the inclusion of a triangle and verifies the purchases for all four subsets of $`\{a,c\}`$. It covers ordinary labels directly on these small instances. It separately exercises the double-owner rule, without implementing the general branch proof. The packing numbers of $`F,(F-M)+xU,F+xU`$ are $`10,10,10`$ in the first case, $`10,10,11`$ in the next two and $`12,12,13`$ in the last. The packing number of $`F-M`$ equals that of $`F`$ in all four cases. In the middle two cases, removing the matching keeps the pendant leg at the new tip.

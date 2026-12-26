# A strict cover bound for all type 3 exceptional owners

26 December 2026 UTC. Partial theorem for [Tuza’s conjecture](https://doi.org/10.1007/BF01787705). See [Tuza, Example 1, p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2), [the source record](sources.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the arguments, computations and independent agent-assisted reviews. No priority claim.

## The result

A triangle packing consists of pairwise edge-disjoint triangles. Fix any maximum packing of size $k$ in a finite simple graph $G$. A four-clique with one packed triangle and three unused edges is a unit. So is a five-clique with two packed triangles and four unused edges. Call a packed triangle an owner. It is exceptional if it belongs to no unit. Delete the edges of all exceptional owners to obtain $R$. An exceptional owner $abc$ has type 3 if some vertex $t$ is adjacent to all three of $a,b,c$ in $R$.

**Theorem 1.** Choose any nonempty family of type 3 exceptional owners. Let $m$ be the number of exceptional owners outside the chosen family. Then the minimum number of edges meeting all triangles satisfies

$$
\tau(G)\le 2k+m-1.
$$

**Corollary 2.** If at most one exceptional owner is outside type 3 then $\tau(G)\le 2k$. If every exceptional owner has type 3 and at least one exists, then $\tau(G)<2k$.

**Proof of the corollary.** Take every type 3 owner in Theorem 1. If none exists, the hypothesis leaves at most one exceptional owner in total. Apply the [unit argument](../packing-units/units.md) in that case. $\square$

Thus every maximum packing of a counterexample to Tuza would have at least two exceptional owners outside type 3. Such owners either have no page or have pages on just one base, where a page uses one owner edge and two edges of $R$. This follows from the [tip lemma](../packing-units/path.md). The theorem does not bound the number of these other owners in an arbitrary maximum packing.

## Proof of Theorem 1

**1. Pay the owners with just one mark.** At a chosen owner $abc$ the tip lemma gives exactly the three pages on $t$. Mark $ab$ if the opposite spoke $ct$ is packed, and similarly for the other two positions. If no spoke were packed the four vertices would form a unit, contradicting exceptionality. Buy all three edges of each owner outside the chosen family among the exceptional owners. For each chosen owner with just one mark, buy that position and its opposite spoke. These two edges hit the owner and its three pages. Its two remaining positions can still occur in triangles involving other owners. Call each of them a virtual connector. The remaining chosen owners have at least two marks. Call these the core.

When the core is empty, the [direct exchange](direct.md#1-the-additional-demands) and [localization](../labels/localization/localization.md) leave no demand. Indeed an ordinary pair needs a mark on each participating position. A triangle on three chosen owners needs two marks on the triangle. In addition, every triangle entirely in $R$ belongs to a unit by the [unit lemma](../packing-units/units.md). The minimum unit covers cost two per packed face. Some paid spoke belongs to such a face since our chosen family is nonempty. Make that spoke part of a minimum unit cover. In a four-clique include the opposite edge. In a five-clique take the edges inside the parts of a partition of sizes two and three, putting the spoke endpoints in one part. The duplicate saves at least one of the $2k+m$ purchases.

**2. Treat the remaining demands.** Suppose the core is nonempty. Every unpaid triangle involving a core owner other than the owner and its pages is either a triangle on three core owners or an enlarged pair demand. Such a demand consists of two core positions and one connector, either an edge in $R$ or a virtual connector. This reduction is [proved here](direct.md). The distinction matters because a virtual connector is itself packed. Moving its owner to a page in an exchange needs two more edges, and those edges can interfere with other changes of packing.

Use the [two-mark cover](donor-geometry.md) with the enlarged demands. It buys uncut positions for a common random vertex cut, thus paying for every triangle on three core owners. At each core owner involved in pair demands, all the demands use one position, or there are just two such positions and a common connector. In the former case call the owner uniform. The [direct proof](direct.md) and [contact lemmas](virtual-structure.md) justify these roles and the independence and request rules needed for the cost argument.

**3. Bound the number of possible partners.** A slot is an edge of a packed face in a unit. A distinguished slot is the opposite spoke of some core position in an enlarged demand. Several positions can use one slot. Each distinguished slot has a label shared with its partner slots. At a uniform owner the degree is at most the number of other distinguished slots of its label, by [distinctness of the partner slots](virtual-structure.md#objective).

If two slots of a face are distinguished, each uniform occurrence at either has degree at most three. Compare it to any occurrence at the other slot. For different tips apply the [unequal-tip exchange](unequal-virtual.md). For a common tip apply the [equal-tip exchange](equal-geometry.md). In each proof too many partners would allow an increase of the packing.

If all three slots are distinguished then at most one slot has any uniform occurrence of degree three. Indeed, suppose two slots had such occurrences. Choose those two and any distinguished occurrence on the third. Orient each edge from the owner's vertex to its tip. Every orientation of a triangle contains a directed path of length two. The path uses one of the two selected high-degree occurrences, and its edges have different tips and different initial vertices. The stronger part of the unequal-tip exchange gives degree at most two there, a contradiction.

**4. Save one payment.** These are precisely the hypotheses of the [mixed budget](mixed-budget.md). Its proof gives expected cost at most $2k+m$, counting each of the earlier purchases in Step 1 before taking their union. If any enlarged demand occurs there is a face with a distinguished slot. Each such face has **strictly positive** margin. In the finite table the minima in the four relevant rows are positive. A fixed face has margin at least $2043/12800-1/7>0$, a slot with at least 29 counted occurrences suffices by $29/20-3/7>1$, and all other pruning discards only strict inequalities. If there are no enlarged demands, each core owner instead leaves at least $1/4-2(137/2000)=113/1000$ before the unit calculation. In either case the expected cost is strictly below $2k+m$. Since the number of edges purchased is integral, some outcome costs at most $2k+m-1$. $\square$

## Checks and scope

The [contact and unequal-tip review](virtual-review.md), [equal-tip review](equal-audit.md) and [budget audit](mixed-audit.md) cover separate parts of the proof. The equal-tip review identified a forced-edge problem with the initial exchange. The revised proof treats the affected unit separately and counts any switch it blocks. A [fresh independent review](combination-audit.md) checked the repaired argument, the degree conditions and the final deduction. Its [local alias test](combined-alias.py) checks 467 insertion choices. Review hashes identify the drafts before publication edits.

Use Bash and Python 3.10 or later with assertions enabled. From this folder run

```sh
bash mixed-check.sh
```

Expect `PASS enlarged demands`. The [script](mixed-check.sh) compares the local packing checks and two computations of 1,614,979 face inequalities with their recorded output. These are counts of local tests. The deductions about arbitrary graphs use the written arguments. The [two-mark theorem](donor-guide.md) and its dependencies have separate reproduction instructions.

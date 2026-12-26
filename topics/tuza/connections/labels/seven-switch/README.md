# Changing at most two of seven prescriptions

**Partial theorem toward [Tuza's question](https://doi.org/10.1007/BF01787705).** Fix seven type 3 exceptional owners in a maximum triangle packing and prescribe any edge in each. Let $b$ be the minimum cost of covering the remaining triangles in the union of the seven owners. Then $b\le4$. Mark a position when the opposite spoke is packed. If at most three owners are fixed, switching at most two other prescriptions to marked edges suffices for $b\le3$. For two fixed owners one switch suffices.

Apply this with the [pair prescriptions](../../frontiers/transport/proof.md). The fixed prescriptions must already meet every pair demand if we want to preserve that part of the argument. Recompute requests after the switches. When these are all seven exceptional owners, the [rounding bound](../rounding/rounding.md) now gives $\tau\le2\nu-1$ under the stated condition on fixed prescriptions. Even without that condition the first bound implies $\tau\le 2\nu$ because seven requests force an odd unit. In a larger system changing a prescription could revive demands between different groups.

## Exhaustive argument

Apply [uniqueness](../rounding/argument.md) to the seven owners. Every non-owner triangle contains at least two marks by the [two-mark lemma](../../frontiers/transport/triples.md). This includes triangles already hit.

The [enumerator](gen.cpp) uses the incidence recursion, trade test and branching on a demand from the [six-owner proof](../rounding/argument.md#six-owners). When a system survives with some $b>3$, generate all permutations of its owner names and store the sorted multiset of vertex incidence masks. Thus only the first representative of each orbit is printed. The [counts](summary.log) give 5,593,833 systems. Among them 177,660 survive, in [45 orbits](reps.txt). The others are excluded by a second decomposition or have cost at most three for every prescription.

For each representative the [switch calculation](screen.py) tries all $3^7$ choices, evaluating the residual minimum by branching on each edge of one unhit triangle. It finds [328 prescriptions](screen.log) across the representatives with cost above three, all of cost four. In the output the columns are the zero-based orbit index, maximum cost, number exceeding three and minimum blocking size.

Call an edge good if changing its owner's prescription to this edge brings the cost down to three or less. Join two owners if one triangle contains good edges of both. Unless the fixed owners form a vertex cover of this graph, two good edges on one triangle are available. At least one is marked. The [independent enumeration and two exceptional cases](review/review.md#extension-to-three-fixed-owners) show that every vertex cover has size at least three, and give explicit switches in both cases admitting a cover of size three. This proves the theorem.

**Formal verification — ⬜ None.** ProgramComputer with OpenAI Codex, 24 December 2026. The [agent-assisted review](review/review.md) includes the reviewer's extension to three fixed owners. The coordinating agent checked those two cases against the eight demands and reproduced the independent log. No priority claim. [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) remains open.

## Reproduction

Run `bash check.sh` from this directory with a C++17 compiler and Python 3.10 or later with assertions enabled. The [checker](check.sh) compares both enumerations and the switch calculation with their logs. Expect a final `PASS`.

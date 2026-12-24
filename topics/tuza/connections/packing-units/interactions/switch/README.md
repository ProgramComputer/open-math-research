# Switching chosen pages

**Partial theorems on T1.** AI Math Experiments asks the [pure type-one question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md) as a step toward [Tuza's conjecture](https://doi.org/10.1007/BF01787705). Fix a maximum packing $P$ of $p$ triangles in a finite simple graph. A page is another triangle containing just one packed edge. Each packed triangle must have at least one page, and all its pages must use the same packed edge, its base. Pay all $p$ bases. Can at most $p$ more packed edges always hit all remaining triangles?

**Formal verification — ⬜ None.** These are written proofs with separate agent-assisted reviews and exact checks of examples. ProgramComputer used OpenAI Codex for development and review. Neither general T1 nor the full graph conjecture is resolved.

## When a page can interfere

The two remaining edges of a packed triangle are legs, directed from their common vertex, the apex, to the ends of its base. Choose one page per packed triangle. The hinge joins the apex to the chosen page tip. If present, it must be packed, since otherwise the triangle would have pages on all its edges. The difficulty is that the hinge can be a leg we still need to pay for.

* If every chosen hinge is a leg, draw an arrow from the packed triangle to the owner of that leg. [With no reciprocal arrows](argument.md), the distinct chosen hinges suffice. See the [independent proof check](../switch-review.md).
* If the two members of each reciprocal pair receive no arrows from outside the pair, [a different payment for the pair](isolated.md) suffices. This permits $K_5$. See the [independent review](../isolated-check.md).
* [Two complementary covers](../all-leg/README.md) remove the restriction on outside arrows when every chosen hinge is a leg. The [independent reconstruction](../all-leg/review/review.md) checks the corrected simultaneous switch.
* At the opposite extreme, suppose every chosen hinge is absent or already bought as a base. The [two-mark argument](../roles/argument.md) gives the desired bound if the specified triangle of bases with a common tip and two outgoing connectors does not occur. The [review](../roles-review.md) checks why one payment can then meet two demands. For graphs with no four-clique there is a [shorter argument](../active/marking.md).

## A limit on simply buying the hinges

Take the union of the four packed triangles $vzt,szd,xva,xsb$ and pages $xzt,xzd,sva,vsb$, using eight distinct letters. The two packed triangles with apex $x$ point to each other. Each also receives an outside arrow. The distinct hinges are $vx,sx$. Paying the four bases and just these two edges misses $svz$. Adding $vz$ fixes the cover within the budget. This example obstructs the stated payment rule only.

Use Python 3.10 or later with assertions enabled. In this directory run

```sh
python3 -B outside.py
python3 -B verify_switches.py
```

Compare with [the example output](outside.log) and [the exchange counts](verify_switches.log). The first program reconstructs all sixteen triangles and checks all packings up to size five. There are 38 packings of size four and none of size five. The second tests 117 local assignments in 34 groups. It checks the indicated insertions for edge reuse. Exhaustion of the mathematical cases is proved in the written argument.

The [all-leg theorem](../all-leg/README.md) allows outside arrows. In the [mixed case](../two-leg/README.md) the remaining question concerns triangles with three legs. See the [literature comparison](../active-review.md) and [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343). No priority claim.

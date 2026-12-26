# Review of repairs after a random cut

Independent agent-assisted mathematical review on 26 December 2026 UTC by the coordinating agent, separate from the Tuza agent who developed the [matching estimate](adaptive.md) and [mixed application](mixed-repair.md). Open review. No Lean or Rocq checks.

**Verdict.** Both conditional arguments pass. The existence of a suitable family and partition with small enough cost for every graph remains open.

## Mathematical checks

1. Given two adjacent contacts, two assignments to their four vertices out of sixteen miss both. A neighbor cannot have a tip among these vertices, since the resulting contact would also meet the second contact. Coincidences between the two lists of tips can identify fair bits or reverse their signs. For the reversed case the two supporting sides must have disjoint ends. For a shared red edge the two other edges to the repeated tip must agree in color. For a shared blue edge they must both be blue to obtain reversed signs. The two supporting sides must then be red by the no-singleton hypothesis. This proves the bound of one reversed pair even with unselected contacts or all-red triangles.
2. The matching bound handles a leaf by charging at most one unit to its neighbor. Surviving weights never decrease even at the change of formula at degree one. At an extreme point the number of tight vertices per fractional component is at least its edge count. Each leaf would be slack, so only cycles remain, necessarily odd by the alternating perturbation. Triangle-freeness is used in rounding these cycles.
3. I reconstructed the conditional degree table independently with signed bit indices and exact fractions. The margins per vertex against the [Heckman–Thomas bound, p. 1](https://thomas.math.gatech.edu/PAP/514.pdf#page=1) are $17/192$, $173/3360$ and $11/4480$ in increasing order of degree. I compared the source definition of a difficult component. Its difficult blocks are disjoint by the degree limit. Contracting them gives a tree, so the claimed lower bound on degree-two vertices holds and the penalty is covered.
4. Deleting unchosen packing edges permits an arbitrary packing of the remaining graph to be combined with the deleted triangles. The private-page hypothesis in Corollary 2 guarantees two blue edges, and independence in the contact graph means edge-disjointness.
5. For the mixed application the [original purchase rule](multiple.md#5-the-cover) keeps every uncut core position and leg. Purchases at pageless owners can be withdrawn without losing any purchase inside a unit. Replacing their three purchases by the uncut positions saves $3/2$ per such owner in expectation. After the fixed deletions an extra blue edge costs at most half a unit in expectation. Triangles without a withdrawn purchase retain their cover. Remaining contacts are paid by common-edge groups or the induced matching argument with the same fair bits. The two estimates can be added even when purchases coincide. If both the type 3 and two-page sets are empty, simply cover the units and buy all exceptional positions before the replacement.

## Reproduce

Use Python 3.10 or later with assertions enabled and a shell with `diff`. Run from this directory.

~~~sh
python3 -B adaptive-check.py | diff -u adaptive-check.log -
python3 -B mixed-repair.py | diff -u mixed-repair.log -
python3 -B repair-review.py | diff -u repair-review.log -
~~~

All comparisons passed. The first two checks include 347 and 433 valid local color assignments respectively. The [independent calculation](repair-review.py) checks the conditional minima and comparison constants in its [log](repair-review.log). These finite calculations supplement the structural arguments.

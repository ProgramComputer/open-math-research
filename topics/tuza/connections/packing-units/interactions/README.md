# Paying for interactions in one maximum packing

These are partial results on [Tuza's question](https://link.springer.com/article/10.1007/BF01787705#Abs1). In a finite simple graph, $k=\nu(G)$ denotes the maximum number of edge-disjoint triangles. We seek a set of at most $2k$ edges meeting all triangles. The general conjecture remains open.

**Formal verification — 🟩 Full Lean for the [four-clique-free marking theorem](../../../supported-marking/README.md).** The other results here have ⬜ None. The mathematical reviews and computational cross-checks are agent-assisted. ProgramComputer used OpenAI Codex for proof development, verification and writing. No priority claim. [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) tracks the outstanding questions.

## Three reviewed extensions

* [Mixed hinges](two-leg/README.md) allow both types of choices and give a simultaneous cover within budget of every triangle with an unpacked edge. Triangles with three packed legs remain.
* [No leg hinges](freehinges/README.md) treats the opposite extreme to all-leg choices. It allows three bases to form a triangle.
* [Packed hinges and private four-cliques](packed-hinges/README.md) permits a hinge to belong to a packed triangle with pages on all three of its edges.

Each argument has a separate mathematical review and independent checks. The last argument now explicitly includes packed clique edges among the live cases.

## What remains after paying for cliques

Fix a maximum packing. Its members are called owners. A [unit](../units.md) is a four-clique with one owner and every other edge unused, or a five-clique with two owners and every other edge unused. Call owners outside all units exceptional. They may touch arbitrarily many units. Remove the exceptional edges to obtain $R$. Every triangle of $R$ lies in a unit. Minimum unit covers together cost at most twice the number of owners in units.

* [At most four exceptional owners](four/four.md) suffice for Tuza's inequality. The proof reduces arbitrary orders to four templates. The [C++ checker](four/verify.cpp) and [independent Python implementation](four-review/check.py) agree on all 1,356,123 assignments. The two remaining local tables admit a direct packing improvement.
* For arbitrarily many exceptional owners, the [demand test](cycle.md) proves the inequality when the graph of unpaid interactions has at most one cycle per component. It is enough to find one packing and one choice of unit covers. An [exchange of seven triangles for eight](marks.md) ensures that the pairs needing extra payments form a matching. See the [independent review and examples](cycle-review.md) and [exchange check](exchange-review.md).
* When the intersection graph of the exceptional owners is a forest with $c$ components, the [rooted construction](forest/forest.md) gives the [sharp bound](forest/deficit.md) $\tau(G)\le 2k-\lceil c/2\rceil$. A request for one edge in a unit cover can save an extra payment. At least half the savings can be realized together. See the [independent check](forest-review-final.md) and [sources](forest/checks.md).
* If the exceptional owners have a common vertex, the [fan argument](apex/overlap.md) proves the inequality when each relevant unit shares at most one distinct edge with the other relevant units. It also treats [certain groups with several shared edges](apex/centers.md). The [disjoint case](apex/classified.md) states a variant for a prescribed fan of packed triangles. See the [independent review](apex-review.md) and [sources](apex/sources.md).

## Deleting owners before choosing unit covers

The [expansion argument](expansion.md) reduces the four-owner condition to the part of the interaction graph left after peeling vertices of degree at most one and setting aside pseudoforest components. It also gives a necessary neighbor assignment for any first failure, with one assignment prescribed in advance. The [spectral example](cayley/proof.md) shows exactly why the deletion rules alone do not settle the conjecture.

## A second test using just the packed edges

Suppose there is no four-clique. Let $a$ count owners admitting another triangle with just one packed edge on that owner. Among these, let $r$ count those admitting at least two such triangles. The [marking proof](active/marking.md) gives a cover **within the given packing** of size at most $3k-a-r$. This proves the factor two whenever $a+r\ge k$. It settles the four-clique-free case of [AI Math Experiments' T1 question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). See the [earlier argument](active/argument.md), [first review and literature](active-review.md) and [independent reconstruction](mark-review.md).

[Two covers for all leg hinges](all-leg/README.md) allow arbitrary outside choices into reciprocal pairs. This settles the pure type-one question whenever each owner has a page whose hinge is a leg. [Choosing pages and switching the packing](switch/README.md) gives the earlier cases and a test at the opposite extreme, when no chosen hinge is a leg. The eight-vertex example there explains why buying only the chosen hinges can fail.

## Open step

When several cycles meet, an owner may have to help more than one neighbor. Some local choices cover several demands at once. The outstanding question is whether these shared payments, together with changes of packing, are always sufficient. A separate obstruction in T1 is that a chosen tip can be adjacent to the apex through another owner's leg.

## Local checks

Use Python 3.10 or later, Clang or GCC with C++17, and assertions enabled. The [four-owner enumeration](four/four.md#reproduce) and the [spectral example](cayley/proof.md) use exact computations. The other scripts provide cross-checks. To run all self-contained checks here, use

```sh
bash verify.sh
```

Expect the two four-owner computations to give the same assignment counts, 4,022 local patterns in the cycle test, and the final line `PASS`. For the optional graph collections, the [first review](active-review.md#independent-finite-tests) gives their sources and checksums. Place the two files in `activecheck/`. Then follow the [cycle](cycle-review.md), [forest](forest-review-final.md) and [marking](mark-review.md) reviews.

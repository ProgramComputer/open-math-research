# Independent review of the expansion test

24 December 2026. Agent-assisted mathematical review of [the expansion argument](expansion.md) for Tuza issue 343. **Pass for the partial theorem and the stated necessary conditions.** I found no substantive gap. I read the draft independently of its development. I used the [repository's statement of Tuza's conjecture](../../../eligibility.md) and the packing-unit arguments at revision `6cfe613d1cc92332354c0842d05c764762a6be62`. I checked the use of the earlier four-owner result, including its cover choices. I did not repeat its finite enumeration.

The sufficient condition requires **one** maximum packing of a finite simple graph and **one** legal sequence, possibly empty. At its end, count the owners in all components of $L$ having more edges than vertices. The bound of four applies to their combined count. The proof establishes $\tau(G)\le 2\nu(G)$ under this condition. The proof leaves the general conjecture and classification at equality outside its scope. There is no Lean or Rocq verification or priority assessment in this review.

## Deletion rules — pass

Deleting the edges of $q$ exceptional owners reduces the maximum packing size by exactly $q$. The surviving packing gives a lower bound, and any packing after deletion extends by the $q$ deleted triangles. Each [unit](../units.md) uses only its own packed edges and unused edges, so it persists. A surviving clique has the same packed faces and unused edges as before. This excludes new units. Subtracting the other exceptional edges still gives the original $R$, so the [page types](../path.md) also persist.

The first rule costs $|S|+3|T|\le 2(|S|+|T|)$. Every triangle meeting a deleted edge of $T$ is paid. The test covers those meeting only the deleted edges of $S$ among the removed edges. For independent $S$, each triangle meeting an owner of $S$ is that owner, a page on its chosen base, or a triangle using an edge of a neighbor. Thus the proposed neighborhood choice works even for an isolated owner.

For a type 3 vertex of degree at most one, three-owner triangles are impossible. In each remaining two-owner triangle the third edge is in $R$. The [local lemma](forest/forest.md#the-local-packing-obstruction) concerns exactly these edges and needs no forest assumption. One spoke of the owner covers all the two-owner triangles. Together with its opposite edge to the tip it covers the owner and all its pages. In the absence of two-owner triangles any opposite pair works. The tip edge may stay in $R$ and any repeated purchase is harmless.

Recompute the links from all surviving triangles before taking account of payments. A third deleted owner can remove the only witness to a link between survivors. No witness can be created.

## Strict expansion and a prescribed assignment — pass

In an edge-minimal strict failure either deletion would extend a cover of a proper edge restriction within the required budget. This excludes both rules. The singleton cases give minimum degree at least two when $L$ is nonempty. Every nonempty independent set of type 1 or 2 owners must have strictly more neighbors than members.

Here $N_L(A)$ means the union of the neighborhoods of the vertices of $A$, including neighbors in $A$. Let $I$ consist of the isolated vertices in the graph induced by a set $A$ of sources. All of $A\setminus I$ appear on the right as neighbors. If $I$ is nonempty it contributes at least $|I|+1$ further neighbors outside $A$. When $I$ is empty, equality in Hall's bound requires that there be no external neighbor of $A$. Thus every tight set is a union of whole components of $L$.

Fix one arc $u\mapsto v$. Any previously tight set of sources omitting $u$ omits its whole component, including $v$ and every neighbor of $v$. Deleting target $v$ therefore costs it nothing. Every other remaining set can lose one target and still satisfy Hall's bound. A matching of the reduced graph extends by the prescribed arc. When every owner is a source, the injection restricts to a permutation in each component. Either direction of an edge can be prescribed individually. A bipartite component fails strict expansion on a side of maximum cardinality, including when the two sides have equal size.

## Sharing the unit covers — pass

Let $a$ count ordinary owners, $b$ the exceptional owners in the components with excess edges, and $c$ the remaining exceptional owners at termination. The two restrictions obtained by adjoining the respective exceptional families to $R$ have maximum packing sizes $a+b$ and $a+c$. Both have exactly the original units by the deletion argument.

The [four-owner construction](four/four.md) on the first restriction supplies **some** minimum cover of each unit as part of a total cost at most $2(a+b)$. It may choose these covers to suit that restriction.

* With overlapping units it prescribes a shared edge in two minimum covers. The duplicated payment funds the extra cost of fully paying an owner. Keep the saving in this first total.
* The finite cases use unrestricted minimum covers or prescribe an edge in one or two distinct units. Opposite pairs in a four-clique and the edges within parts of a balanced split in a five-clique allow such choices.
* In the edge-disjoint [fan case](apex/overlap.md), irrelevant units receive minimum covers and the deferred units receive balanced splits. If there are no unpaid crosses in a deferred unit, any balanced split works. Paying both spokes when the old pages have already been met leaves these clique covers available.
* In the remaining pseudoforest cases the demand proof itself starts with minimum covers. The case $b=0$ requires only those covers.

On the second restriction the [demand proof](cycle.md) accepts **any** such fixed choices. Buying type 2 bases and removing covered demands gives a subgraph of a pseudoforest. Marked pairs are still a matching by [the prepayment lemma](marks.md). Each pair pays four edges including its bases. Other owners use at most two each, including the choices on a three-owner cycle. The all-type-3 cycle argument needs only that the unit covers already meet every triangle in $R$. The proof never changes a unit choice. Consequently at most $2c$ new payments suffice, even if additional edges of $R$ paid by the first construction are ignored.

A triangle using exceptional edges on both sides would witness a link across distinct components. All triangles in $R$ are already covered. Thus the combined cost is at most $2(a+b)+2c$. Restoring an earlier deletion of $q$ owners adds at most $2q$ edges. The argument makes no assumption that the four-owner construction would accept arbitrary unit covers fixed in advance.

## Initial 2-core — pass

Repeatedly remove a vertex of current degree zero or one by the corresponding rule, also removing its neighbor when required. Each step deletes at least one vertex. Every nonempty terminal graph has minimum degree at least two and is a subgraph of the initial $L$. No vertex of this terminal graph can be the first of its vertices removed in ordinary degree peeling, since it would still have two neighbors there. Hence it lies in the initial 2-core. Every subgraph of a pseudoforest is a pseudoforest. Even if a component splits, all vertices counted by the terminal test therefore lie among those counted by the initial 2-core test. The terminal graph may be smaller than that core.

## Wording

The initial draft said “after any sequence” and explained in the proof that existence suffices. I checked the revised theorem with “after some sequence”. This resolves the ambiguity. I recommend defining $N_L(A)$ explicitly for sets containing adjacent vertices and using “recompute the links” to distinguish $L$ from the graph after unit payments.

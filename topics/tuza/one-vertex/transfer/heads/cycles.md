# A collision-free choice for directed cycles

Proposed partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). ProgramComputer with Codex, 29 December 2026 UTC. See the [independent review](cycles-review.md). No Lean or Rocq coverage.

Use [the common-head hypotheses](common-head.md) up to the definition of missed triangles. Discard the assumption that these triangles share a head. Every dropped base is a supported, exposed and blocked owner, oriented from the row of its remaining active leg. That leg is purchased in the original spoke cover. Every exceptional base in $J$ has an exposed owner whose tip has only the two head neighbors of that base.

**Theorem.** If the missed triangles have an edge-disjoint family of cyclically oriented members meeting all missed triangles in edges, then $\tau(F+xU)\le2q$. In particular it suffices that every missed triangle be cyclically oriented, with arbitrary intersections.

## Why one edge per triangle suffices

Let the family have size $t$. Keep all three bases of every selected triangle in the spoke cover. This hits all previously missed triangles. For the moment pay $3t$. Reoptimize the reached part of the bipartite graph in each row after deleting the left sources of all these bases. Keep the matching and the left payments on the unreached part, as in the [one-matching proof](common-review.md). No new base drops, because on the reached part the initial cover used only right vertices. Write $p,p'$ for the original and new matching sizes. The cover charge decreases by exactly $p-p'$.

In the comparison packing, add the $t$ triangles. Their bases are blocked and none is used by an alternate in the revised matching. Thus $g+m'+t\le D$. The [two-cover estimates](matching.md#5-accounting) now sum to at most

$$
4q-g+3t-(p-p')+p-p'-2t=4q-g+t.
$$

It remains to save one payment per selected triangle. Choose one exceptional edge of each. Omit the payment for the remaining active leg of its blocked owner. This is legal if no two omitted legs share an ordinary contact. In fact each restored base is present, and no other base can have an alternate at this exceptional tip. Its matching label is designated and paid. Internal ordinary contacts with an unblocked owner are already met on the unblocked side. If the other leg of a contact is blocked, that contact is a row edge, so both payments were made before the deletions. Contacts with an unexposed tip are met by the unexposed procedure alone.

## Choosing the exceptional edges

For one selected cycle and any of its vertices $i$, write $ijR$ for the native owner of its outgoing edge. Put $h$ in $P_i$ whenever an internal ordinary contact $iRS$ has partner owner $ihS$. Here the sets are local to the cycle. They are nonempty by support. Every partner head lies outside this triangle. It cannot be $j$ by base uniqueness. It cannot be the predecessor of $i$ since the incoming edge has its sole active leg at the predecessor.

**Lemma.** There is a directed side $i\to j$ with $P_i\subseteq P_j$.

*Proof.* No choice of one partner at each head can have three distinct partner heads. Otherwise remove the three cycle owners and the three partner owners in the graph with spokes and without $M$. Insert the three ordinary contacts, the three spoke triangles on their partner bases and the original cycle triangle. The six removed owners are distinct by their bases. The spoke bases have disjoint head sets. Two selected ordinary labels cannot agree. For successive heads $i,j$ their outgoing tips are distinct, since the two owners share $j$. A common label would join those two tips and give activity at the $j$ leg of $ijR$ as well as the $i$ leg. Thus the contacts use distinct labels and disjoint released legs. The replacement would gain one.

By Hall's marriage theorem, two sets are the same singleton or the union of the three sets has size at most two. In the first case use the side between those two heads in its given direction. In the second case if there is no repeated singleton then either all three are the same pair or some singleton is followed by the full pair around the cycle. In either event a side has the desired inclusion. $\square$

Choose any such side from each selected cycle. It is exceptional, because a common partner head $h$ gives arrows $i\to h$ and $j\to h$ witnessed on different labels by the preceding proof.

Suppose two omitted legs share an ordinary contact. They must have the same row $i$, so let their bases be $ij,ik$ with $j\ne k$. Index the sets by the two cycles $A,B$. The contact makes $k$ a partner for $i$ on $A$ and $j$ a partner for $i$ on $B$. Hence

$$
k\in P_i^A\subseteq P_j^A,\qquad
j\in P_i^B\subseteq P_k^B.
$$

The first inclusion gives an exposed owner of $jk$ active at $j$. The second gives an exposed owner of the same base active at $k$. The two owners must be the same, contradicting the single-active-leg hypothesis at exposed tips. Thus the savings are simultaneous. The sum of the cover costs is at most $4q$, proving the theorem. When all missed triangles are cyclic, any maximal edge-disjoint family meets every missed triangle in an edge.

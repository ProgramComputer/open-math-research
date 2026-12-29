# A path test for the remaining contacts

Research note for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Reviewed partial theorem. [Independent agent review](../path-review/REVIEW.md). No Lean or Rocq proof.

Use [the propagation lemma](propagation.md). Each thin owner sees at most one ordinary label and at most one matching label. Each thick owner has just one thick leg and its opposite leg is inactive. Write $`s`$ and $`t`$ for the numbers of thin and thick owners. We spend one purchase per owner and need at most $`s+t=q`$ further purchases.

## How a single extra packing member arises

Make one vertex for every contact label and one for every thin owner. Join a thin owner to each label of a contact touching it. Keep isolated vertices. In a component with $`n`$ labels and $`m`$ owners there are at most $`2m`$ incidences and at least $`n+m-1`$. If $`n\le m`$, buy the labels using at most the $`m`$ extra purchases budgeted for these owners. Otherwise $`n=m+1`$ and every owner has degree two. Suppressing the owners gives a tree on the labels. This includes an isolated label.

Call a contact on a label one of its choices. Distinct labels can have conflicting choices only on a shared leg. If that leg is in a thin owner, the labels are adjacent in the tree. Conflicts between the choices of any two labels form a matching, since their common tip and the head determine both choices.

In a tree component consider any nonempty simple path of labels, including a single vertex. At each vertex choose a contact of that label. Call this a **gain** if at each vertex the chosen contact meets exactly the thin owners corresponding to the path edges incident there, and at each path edge the two incident choices use opposite legs of that owner. An internal contact cannot conflict with any other choice on the path. Indeed an internal choice uses two thin owners and has no thick leg. An end choice has at most one edge in a thick owner if the path has positive length. Two end choices could in principle share a thick leg when their labels meet, so **also require that the chosen contacts be pairwise edge-disjoint**. With this requirement a gain on $`k`$ labels replaces $`k-1`$ thin owners by $`k`$ contacts.

A shared thick leg can occur in choices at nonadjacent labels of the same tree. To handle this without assuming additional separation, also use **weak gains**, satisfying the incidence and opposite-leg tests only. A weak gain failing disjointness has endpoints that share an edge in a thick owner. This distinction matters below.

**Lemma 1.** If a tree has no weak gain, its choices can be covered with $`m`$ payments by label edges and thin legs.

*Proof.* Impose conflicts only at thin legs. Suppose one could choose one contact per label with no such conflict. Direct an arc from each label across each thin owner met by its choice. In a sink strongly connected component every internal edge is used in both directions, since the underlying graph is a tree. No vertex has more than two outgoing arcs. This component is therefore a path or a singleton. The choices give a weak gain, contrary to hypothesis.

To convert the failure into a cover, root the tree and compute the choices at each vertex extendible without thin conflicts throughout its descendant subtree. Choose a deepest vertex with no extendible choice. Each of its choices is blocked by some child with exactly one extendible choice. This uses the matching property of conflicts across a tree edge. Distinct choices require distinct such children. Buy their shared legs to pay for the conflicting pairs. At every selected child its unique extendible choice has now been paid. Continue the same procedure there for every other choice. The visited subtree uses one purchase per tree edge. Elsewhere buy every remaining label. The total cost is $`n-1=m`$. The argument also permits a vertex with no choices. $`\square`$

## A sufficient condition with a packing certificate

For each contact which touches a thick leg, assign the head of that leg as its tag. All thick legs on a contact have the same head. In particular, buying a spoke and making the switches for this tag covers that contact. The tag set of a weak gain has size at most two since only end choices can use thick legs.

Build a hypergraph with one vertex per tree component and one per tag. Each weak gain gives an edge consisting of its tree vertex and its tag set. For the packing side keep only edges realized by gains.

**Theorem 2.** If the minimum vertex cover size in the weak-gain hypergraph is at most the maximum matching size in the gain hypergraph, then $`\tau(F+xU)\le 2q`$.

*Proof.* For a cover of the weak-gain hypergraph, purchase and switch at all its tags as in the propagation note. For each selected tree vertex buy all its labels, at one extra purchase beyond its own budget of $`m`$. In any unselected tree discard choices having a purchased tag. No weak gain remains, so Lemma 1 supplies a cover within its own budget. Including the earlier components we use at most $`q+s`$ purchases plus the hypergraph cover cost.

Given a matching on the gain side, start with all $`s`$ thin owners and apply each of its gains. No two gains in different components can touch a common thin leg. Shared thick legs are excluded by the tag condition. A shared opposite leg at a thick owner could only be used on matching labels, and those are disjoint at exterior vertices. A shared free leg is likewise impossible. The matching gains therefore give a packing of at least $`s`$ plus the matching size in $`F`$, which bounds that size by $`t`$. This proves the claim. $`\square`$

One may delete a hyperedge containing a smaller edge in the same hypergraph. Do this separately in each hypergraph. Arbitrary deletion of tags is not justified. For instance, if in every weak gain with two tags the same tree also supports a weak gain whose tag set is a proper subset, every inclusion-minimal edge has size at most two. If each such edge has a disjoint realization, the hypergraph after pruning is bipartite with possible singleton edges at tree vertices. König's theorem then applies after first taking all singleton vertices and deleting their incident edges.

The stated test is sufficient and may fail. The ordinary forest proof is recovered when no owner is thick. The new test also permits arbitrarily many active heads whose induced graph is far from independent. The next case is when the two end tags participate in odd cycles. No unrestricted transfer follows.

## Paying whole groups in advance

An obstruction to the matching test need not be an obstruction to the transfer. Several tags whose owners share a tip can sometimes all be purchased before applying the test.

Make a bipartite graph $`B`$ with the heads of thick legs on one side and their exterior tips on the other. Each thick leg gives one edge. Use only the thick leg of a thick owner. Call a tip exposed if some owner represented there has a contact on the leg opposite its thick leg. That contact must use a label in $`M`$.

Select any connected components of $`B`$ which contain a cycle or have at least one unexposed tip. Write $`Y`$ for their heads. First buy the spokes for $`Y`$ and perform the corresponding switches. Discard all contacts using a thick leg at $`Y`$. Construct the thin-owner trees and test of Theorem 2 on the remaining contacts. Keep the original classification of thick and thin owners without recomputing propagation.

**Theorem 3.** The test of Theorem 2 on these remaining contacts suffices for $`\tau(F+xU)\le 2q`$. In particular, the transfer holds whenever every component of $`B`$ contains a cycle or an unexposed tip.

*Proof.* In any selected component write $`h`$ for its number of heads, $`p`$ for its number of tips, $`p'`$ for its number of exposed tips and $`e`$ for its number of thick owners. Connectedness gives $`e\ge h+p-1`$, with a strict inequality when the component contains a cycle. In either allowed case $`e-p'\ge h`$.

The cover argument of Theorem 2 costs at most $`q+s+|Y|`$ plus the new hypergraph cover size. Lift a matching of size $`m`$ in the new gain hypergraph to $`s+m`$ triangles as before. These triangles can meet an owner from a selected component only on the leg opposite its thick one. A contact using that leg must come from a label in $`M`$. At each tip at most one such contact was used, since labels used in the lift are distinct and $`M`$ is a matching. So each selected component supplies at least $`e-p'\ge h`$ untouched native owners. Insert them. This proves $`s+m+|Y|\le q`$ and thus the required cover bound.

If all components were selected, no tagged contact remains. Every weak gain is then a gain. Indeed every possible non-thin common leg of two distinct labels must be a thick leg, and those legs are absent. The two hypergraphs coincide and consist of singleton edges. The test therefore holds. $`\square`$

An additional variant uses any set $`Y`$ of thick heads for which the number of their thick legs minus the number of tips with some corresponding opposite leg on a contact is at least $`|Y|`$. The same proof applies. Simultaneous exposure at a tip counts just once.

A tempting stronger rule is to contract every component of $`B`$ into a single fee, including trees with all tips exposed. The argument above only supplies $`h-1`$ native owners for such a tree when none of its thick legs was spent in the matching. Keeping a gain that used a thick leg can consume another owner. Simply discarding that gain loses its credit. This blocks the proposed contraction. The [branch argument](../branches/branches.md) bypasses it by keeping track of both ends of a gain.

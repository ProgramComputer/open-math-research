# One cut for the matching transfer with independent active heads

Reviewed partial theorem for [Tuza's conjecture, issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). ProgramComputer with OpenAI Codex, 29 December 2026 UTC. [Independent agent-assisted mathematical review](global-review.md) and [finite checks](global-stress.md). No Lean or Rocq proof.

## Statement

Let $`F`$ be a finite simple graph, let $`U`$ be a set of vertices called heads and let $`M`$ be a matching with all its endpoints outside $`U`$. Add a new vertex $`x`$ adjacent exactly to $`U`$. Let $`\nu`$ be the maximum size of a packing of edge-disjoint triangles and $`\tau`$ the minimum size of an edge set meeting all triangles.

**Theorem 1.** Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and there is a packing of size $`q`$ in $`F-M`$ with exactly two heads in each of its triangles. Let $`A`$ be the set of heads occurring in triangles of $`F-M`$ with exactly one head. If $`A`$ is independent in $`F[U]`$, then

$$
\tau(F+xU)\le 2q.
$$

This case of the [stronger matching transfer in TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17) allows all head triangles compatible with independence. The rank assumption at $`K=(F-M)+xU`$ implies every maximum packing of $`F-M`$ uses every head edge, since an omitted edge would allow a further triangle through $`x`$. The theorem makes no assumption that adjoining $`x`$ to $`F`$ preserves the rank. It leaves the unrestricted transfer and Tuza's conjecture open.

## Strategy

Spend one edge per packed triangle and use a vertex cut to pay for the remaining obligations. Menger's theorem equates the cost of the cut with the number of disjoint paths it must intercept. To pay for this cost we find at least as many edge-disjoint triangles in $`F`$ as there are paths.

A head triangle creates a problem for the [earlier cut argument](obstructions/exposed-cut.md). A base might need to be switched to a leg for an ordinary contact yet have an alternate at a free leg, where that switch cannot help. The conflict occurs in an isolated pair with a useful head triangle. Put the ordinary contact labels in the very same network as the bases. Then a path claiming the pair's ordinary label reserves the actual contact for use if two paths hit the pair. It cannot be claimed a second time, even in a different row.

## The packing and its exceptional pairs

Fix the stated packing. Write $`abR`$ for a packed triangle with heads $`a,b`$ and exterior tip $`R`$. It is the owner of the base $`ab`$ and the two legs $`aR,bR`$. An exterior vertex lies outside $`U`$. A leg is free if it is not in the packing. An alternate on $`ab`$ is a triangle $`abT`$ with exterior $`T\ne R`$. Each head edge has exactly one owner. No exterior triangle exists in $`F`$ since it would augment the packing.

A contact $`aRS`$ has just one head $`a`$ and exterior label $`RS`$. It is ordinary if $`RS\notin M`$. Both legs of every ordinary contact are packed. Otherwise append it to the packing, or, if it uses one packed leg, replace that owner by the contact and the triangle through $`x`$ on the owner's base. Either operation would give more than $`q`$ triangles in $`K`$. Every contact on $`M`$ has at least one packed leg, since otherwise it would augment the packing in $`F`$.

Call heads in $`A`$ rows and the other heads columns. A base with a row has exactly one row and will be written $`ab`$ with $`a`$ the row. Call it required if its owner $`abR`$ has $`aR`$ on an ordinary contact. Call it forbidden if some alternate $`abV`$ has $`aV`$ free. A required base that is not forbidden is good.

**Lemma 2.** A required and forbidden base $`ab`$ belongs to a pair $`ab,ah`$ with owners $`abR,ahS`$ and ordinary contact $`aRS`$. Each member has this sole ordinary contact on its row leg. There is an owner $`bhV`$ with $`aV`$ free. Different such pairs have distinct column bases $`bh`$.

*Proof.* Take any partner $`ahS`$ via an ordinary contact $`aRS`$ and any free witness $`aV`$ for $`ab`$. In $`K`$, replace $`abR,ahS`$ by $`aRS,xah,abV`$. If $`bV`$ belongs to $`bdV`$, remove that owner and use $`xbd`$ too. Here $`d\ne a`$ by uniqueness of the base $`ab`$. Unless $`d=h`$ the spokes are disjoint and there is a gain. Thus $`bhV`$ must be an owner. It determines $`h`$, and the base $`ah`$ determines $`S`$. Since $`ahV`$ is also an alternate with $`aV`$ free, the reverse argument gives uniqueness at $`S`$. In particular $`ah`$ is required and forbidden too. We call this an exceptional pair.

If a second pair at row $`f`$ used $`bh`$, it would have the same $`V`$ and $`f\ne a`$. Write its owners as $`fbP,fhQ`$. If $`PQ=RS`$ then $`P=S,Q=R`$ since the packing uses $`bR,hS`$. This would give the ordinary contact $`bRS`$, putting adjacent heads $`a,b`$ in $`A`$. Otherwise replace the four row owners and $`bhV`$ by

$$
aRS,\quad fPQ,\quad xah,\quad xfb,\quad abV,\quad fhV .
$$

The distinct labels, four distinct spokes and freed legs give six edge-disjoint triangles in $`K`$, impossible. $`\square`$

**Lemma 3.** If $`ab`$ is good and $`abT`$ is an alternate with $`aT`$ in the owner $`acT`$ of a forbidden base, then $`bT`$ belongs to a column-to-column owner.

*Proof.* Let $`abR,ahS`$ give an ordinary contact $`aRS`$. The partner $`ah`$ is also good by Lemma 2. Choose $`acV`$ with $`aV`$ free. The four tips $`R,S,T,V`$ are distinct by goodness, forbiddenness and freedom. Neither $`bV`$ nor $`hV`$ exists, since otherwise a good base would be forbidden.

Remove $`abR,ahS,acT`$ and insert $`aRS,xah,abT,acV`$ in $`K`$. If $`bT`$ is packed in $`bdT`$, remove its owner and add $`xbd`$. If $`cV`$ is packed in $`ceV`$, remove its owner and add $`xce`$. Here $`d`$ cannot equal $`a`$ or $`c`$ by base uniqueness and the packing at $`T`$. Also $`e`$ cannot equal $`a,b,h`$ by base uniqueness and the missing legs at $`V`$. If both auxiliary owners occur with $`d=e`$, use $`xbd,cdT`$ instead. The latter uses the base of $`ceV`$ and the released legs $`cT,dT`$. The replacements gain one unless $`d=h`$. Thus the owner $`bhT`$ exists, and both $`b,h`$ are columns. $`\square`$

## A directed network

Call a tip exposed if it is an endpoint of an edge in $`M`$ with at least one contact at a column. For each such edge designate one column contact. Since $`M`$ is a matching, even if all these contacts are used, at most one column leg at any tip is occupied.

Make a vertex for each row base. Mark every good base as a source. Mark as sinks all forbidden bases and all other non-good bases whose owners have unexposed tips. The two markings are disjoint. For each alternate $`abT`$ with $`aT`$ owned by $`acT`$ draw the arc $`ab\to ac`$. These arcs stay within a row. Remove arcs leaving sinks or entering sources. This last convention only omits implications with an already determined end.

Also make one source for each contact label and a sink for each row head. Add the following arcs.

1. For an ordinary contact whose two row bases are good, join its label to its row head.
2. For an ordinary contact of an exceptional pair, join its label to **one** of the two forbidden bases. Choose one at an unexposed tip if possible. Lemma 2 exhausts the possibilities for ordinary contacts.
3. For a label in $`M`$ with a designated column contact, use a single arc to a private sink and ignore all other contacts on that label.
4. On every other label of $`M`$, handle each contact separately. Its head is a row and both tips are unexposed. If some leg is owned by a non-good base, join the label to one such base, which is a sink. Otherwise at least one leg is owned by a good base. Join the label to the row head.

A repeated arc needs only one copy. Keep a witnessing contact. All arcs from labels go directly to sinks. Only vertex capacities matter. In particular all uses of a single label compete for one source vertex.

## A cut gives a cover

Let $`C`$ be a minimum set of vertices meeting every source-to-sink path, allowing endpoints. Let $`S`$ consist of all good bases and all row bases reachable from a surviving source after removing $`C`$. No base in $`S`$ is forbidden or a sink. Every base arc from $`S`$ to its complement meets $`C`$. Indeed, if its tail survived, it would be reachable, and then so would the surviving head.

Use one purchase for each cut vertex. A label buys that exterior edge. A private sink buys its label. A row head $`a`$ buys $`xa`$. A base in $`S`$ buys itself, and a base outside $`S`$ buys its owner's row leg. Separately spend one edge per packed triangle. Buy its base unless that base lies in $`S`$ and its row head belongs to $`C`$. In this last case buy the owner's row leg.

Every direct label arc meets $`C`$. Consequently every contact is hit by its label, a row leg bought for a sink, or a leg of a good owner bought when its head is selected. A label with a private sink is always paid. Every head triangle contains a column-to-column base and every such base is paid. An unpaid base $`ab`$ belongs to $`S`$, and the spoke $`xa`$ and the native row leg were bought. For any alternate $`abT`$, the leg $`aT`$ has an owner since $`ab`$ is not forbidden. If its base is in $`S`$, the same row purchase covers $`aT`$. Otherwise the arc crosses the boundary, and since $`ab`$ is unpaid the other endpoint belongs to $`C`$. This pays $`aT`$. These purchases cover $`F+xU`$ for at most $`q+|C|`$ edges.

## Disjoint paths pay for the cut

The directed vertex form of Menger's theorem gives $`|C|`$ pairwise vertex-disjoint paths from sources to sinks, including disjoint endpoints. Equivalently, split each vertex by an arc of capacity one and use larger capacity than the number of vertices for all links and for connections to a common source and sink. Integral max-flow min-cut gives the same conclusion.

We construct at least $`|C|`$ edge-disjoint triangles in $`F`$. The following choices handle paths that need no further matching.

* For a private sink use the designated column contact. For a row head sink use the witnessing contact. These contacts have distinct labels. Row head sinks are distinct, and no row contact can use a column leg.
* For any path ending at a base with an unexposed native tip, use its native owner. Its column leg is unoccupied by definition. No row contact just chosen can use this owner's row leg. Ordinary contacts lifted directly at a head use two good bases. On $`M`$, the priority in rule 4 ensures no lifted contact at a head touches a non-good owner. These terminal owners are distinct.
* A label path ending at an exposed base must come from rule 2 with both tips exposed. For its exceptional pair use the head triangle $`abh`$. If another path ends at the other member of the pair, take the contact $`aRS`$ as well and discharge both paths. This is possible because the source $`RS`$ occurs just once. The contact's two row legs see no other ordinary contact, and at exposed tips the only lifted matching contacts are on columns. Both bases are sinks, so neither can be internal on any other path. Their column-to-column base is exclusive by Lemma 2. Different pairs thus cause no conflict.

Every remaining path starts at a good base and ends at a forbidden base with exposed tip. Its vertices after the first all have exposed native tips, since non-good unexposed bases are sinks and no other source can occur internally. For each vertex $`ac`$ after the first, with owner $`acT`$ and predecessor $`ab`$, we have a slot with two choices

$$
acT,\qquad abT.
$$

They share the row leg $`aT`$ but have different column legs. The row leg is free for this construction. An internal vertex is non-good and not forbidden, hence has no ordinary contact on that leg. An exceptional sink can have such a contact, but that contact could have been used only when the path itself was already discharged. All lifted contacts on matching labels at exposed tips use columns. The bases of both choices are path vertices untouched by the previous selections. Slots have distinct row legs by the original packing.

Join each remaining path to every column leg still usable at one of its slots. Fix any subfamily of paths. On each one-arc path give the unique slot weight one. On every longer path give each slot weight one half. At a tip with $`k`$ slots there are $`k`$ distinct native column legs. At most one column leg has been used. If a one-arc path occurs here, Lemma 3 gives one additional column leg outside the native list, since a column-to-column owner cannot be a row owner. Hence at least $`k`$ choices survive. Otherwise at least $`k-1\ge k/2`$ survive when $`k\ge2`$. For $`k=1`$ the slot has two distinct legs and at least one survives. In all cases the surviving neighborhood at this tip has size at least the weight there.

Different tips give distinct column edges, and the total weight of each path is at least one. Hall's theorem gives one distinct available column leg per remaining path. Use a witnessing triangle for each. Its row leg is unique and its base belongs to just one path. The row and column legs are different kinds of edges by independence. These are therefore edge-disjoint triangles, disjoint also from all earlier choices.

The resulting packing in $`F`$ has at least $`|C|`$ triangles. Thus $`|C|\le q`$ and the cover costs at most $`2q`$. $`\square`$

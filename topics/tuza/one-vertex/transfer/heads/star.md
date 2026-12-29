# Covering missed triangles through one head

Proposed extension of [the exceptional pair argument](matching.md), 29 December 2026 UTC. See the [independent review](star-review.md). No Lean or Rocq claim.

Use the hypotheses of the proposition there except for the condition that $J$ be a matching. In particular each edge in $J$ still has an exposed tip with no other head neighbors. Use the same designations and the alternating-path minimum vertex cover $L\cup N$ of the bipartite graph $B$. Let $p$ be its matching size. Temporarily ignore triangles entirely among heads. Orient each dropped base by the arrow of its unique supported source, from its row head to the other head. Call the triangles with all three bases dropped missed.

**Proposition.** If there is a head $a$ such that every missed triangle contains an edge directed out of $a$, then $\tau(F+xU)\le2q$. In particular this holds when all edges of $J$ meet $a$.

Indeed, Section 2 of the exceptional pair argument uses the matching assumption only to prove uniqueness of the exceptional edge in a missed triangle. For transitive triangles the two nonsinks span an edge of $J$. For cyclic triangles some two tails span such an edge by the six-for-seven exchange. In each case both endpoints have outgoing edges in the triangle. If $J$ is centered at $a$, the stated condition follows.

## The budget

Permit the initial spoke cover to change. Keep every base already retained. In addition to retaining more bases, we can change which right vertices of $B$ we pay for, provided we still cover $B$. Let $c$ be the net cost increase over $p$, counting the extra retained bases. Suppose a matching of size $p'$ in the original $B$ avoids all sources used by $t$ edge-disjoint missed triangles. The accounting in Section 5 of the exceptional pair argument bounds the sum of the two costs by

$$
4q-g+c+p-p'-2t.
$$

In fact the $t$ extra triangles have all their bases blocked and unused by the matching, so the comparison packing in $F$ gives $g+m'+t\le D$. The new spoke cover still buys the active leg of every original left owner. Thus it suffices to make $c+p-p'\le2t$ while meeting all missed triangles. A covered base should be counted only once, even when justified by several choices.

## A link graph and an augmented matching

Form a link graph on the other heads, putting in $bc$ for each missed triangle $abc$. Mark each vertex as outgoing or incoming according to the direction of its edge at $a$, viewed from $a$. Every link edge has an outgoing end. A matching of link edges gives edge-disjoint head triangles.

Choose any maximal matching of the link edges with two outgoing ends. Let $u$ be its size and $X$ its $2u$ endpoints. Restore the bases $ab$ for $b\in X$. All uncovered edges in the link now go between outgoing and incoming vertices.

Use the alternating reachability set from Lemma 2 of the exceptional pair argument. In row $a$, restrict $B$ to reached left and reached right vertices. Let $b_0$ count these right vertices. Initially we pay for precisely these $b_0$ right vertices in this part, matched to reached left vertices. All neighbors of reached left vertices are reached. The unreached left vertices stay paid and keep their matching to unreached right vertices.

Delete the $2u$ left sources indexed by $X$ from the restricted graph. They were reached because they were dropped. For every remaining link edge $yz$ from outgoing $y$ to incoming $z$, join the left source of $ay$ to a new right vertex indexed by $z$, using the same new vertex for all edges at $z$. These left sources also lie in the restricted graph. Choose a maximum matching and a minimum vertex cover of the augmented graph, both of size $b_1$ by König's theorem. Let $v$ be the number of matching edges incident with new right vertices.

For the new spoke cover replace the old payment of $b_0$ by the augmented minimum vertex cover. A selected original right vertex still buys its target leg. A selected left vertex keeps its base. A selected new vertex $z$ restores $az$. The original graph is covered, since the deleted left sources already had their bases restored. The new edges ensure every remaining missed triangle is hit. Hence

$$
c\le2u+b_1-b_0.
$$

## Paying for the selected head triangles

The $v$ new matching edges complete a link matching of size $t=u+v$. Use the $b_1-v$ original matching edges in the restricted part of row $a$. All sources there required by our triangles are now free. Indeed each is either deleted or matched to a new right vertex.

For each of the first $u$ triangles we need one further source, on the edge between its two peripheral heads. Its row is one of those two heads. For each of the next $v$ triangles, first free the source on its incoming base $az$ in row $z$. These $u+v$ rows are distinct and different from $a$ by the link matching property. Since each source was dropped, Lemma 2 lets us expose them without decreasing any of those row matching sizes. Finally remove any matching edge at the remaining peripheral source of each of the last $v$ triangles. This costs at most $v$ pairs in total. Thus the comparison matching has size

$$
p'\ge p-b_0+(b_1-v)-v.
$$

Adding these bounds gives $c+p-p'\le2u+2v$, as needed. The proof also works independently on vertex-disjoint groups of missed triangles, each with its own center satisfying the proposition. Disjointness ensures that the modified rows do not interact.

# Shared outside partners on disjoint exceptional pairs

A proposed further extension of the [reviewed argument](REVIEW.md). Agent-assisted research, 29 December 2026 UTC. See the [independent review](matching-review.md). No Lean or Rocq verification.

## 1. Statement and idea

Use the hypotheses and notation of [the review](REVIEW.md#1-scope-and-terminology), retaining the paired-support condition. Let $J$ consist of head edges $ac$ for which arrows $a\to h,c\to h$ have witnesses on different ordinary labels for some $h$. These edges are exactly the exceptions to the distinct-label condition.

**Proposition.** Suppose $J$ is a matching. For each $ac\in J$ require that its owner $acT$ have exposed tip $T$ and that $a,c$ be the only head neighbors of $T$. Then $\tau(F+xU)\le 2q$.

The restriction on $T$ ensures that no alternate of another base can request a leg of $acT$. Thus the local exchanges still hold. The remaining obstacle is that some head triangles can lose all three bases. To pay for restoring bases we use the same triangles as extra members of the comparison packing in $F$. Each extra triangle saves two in the sum of the costs. We will lose at most one of these savings when a matching must give up a pair to free the triangle's bases.

## 2. Local conclusions and dropped triangles

The exchanges in [Section 2](REVIEW.md#2-rank-exchanges) that need the distinct-label condition all use it on a receiving base or on an unexposed base. An exceptional $acT$ is neither. Indeed another base cannot have an alternate at $T$, and $T$ is exposed. Every other use of the local designation procedure, including the unexposed payments, therefore goes through.

Run that procedure and delete the marked sources from the left side of its bipartite graph. Write $B$ for the resulting graph between supported sources in live rows and unsupported targets. Each edge stays in one row since its source and target use the same head on the remaining leg. Let $p$ be its maximum matching size. Fix a minimum vertex cover $L\cup N$ as in Section 3 below. Construct the spoke cover using this choice, temporarily ignoring triangles entirely among heads. Every dropped base belongs to a supported exposed owner outside $L$ with a unique arrow. Say a head triangle is *missed* if all three bases drop.

**Lemma 1.** Every missed triangle contains exactly one edge of $J$. Its two endpoints both have outgoing arrows on the triangle.

*Proof.* If the orientation is transitive, the two arrows into its sink have distinct assigned witness labels since their source heads differ. Their two source heads therefore span an edge of $J$. Both have outgoing arrows.

Otherwise the orientation is cyclic. Each selected witness has its partner base outside the triangle, by base uniqueness and the absence of a reverse arrow on an incoming edge. All three assigned labels differ. If all outside partner heads were distinct, the six-for-seven exchange in [Section 3 of the review](REVIEW.md#3-ordinary-activity-on-all-three-sides-is-impossible) would increase the packing rank with spokes. Two partner heads must coincide. The two corresponding rows span an edge of $J$ and each has an outgoing arrow. In either case the triangle contains at most one such edge since $J$ is a matching. $\square$

## 3. Exposing selected sources in the bipartite matching

**Lemma 2.** We can choose the minimum cover $L\cup N$ of $B$ so that, for any list of left vertices outside $L$ with at most one in each row, some maximum matching leaves the whole list unmatched.

*Proof.* Fix one maximum matching. From its unmatched left vertices follow unmatched edges from left to right and matched edges from right to left. Write $Z$ for all reached vertices. Take as $L$ the unreached left vertices and as $N$ the reached right vertices. Every neighbor of a reached left vertex is reached, including its matched neighbor if present. This gives a cover. No reached right vertex is free by maximality of the matching size. The endpoints of each matched edge are reached together. Thus the cover has exactly $p$ vertices, one per matched edge.

Each chosen left vertex lies in $Z$. It is already free or is the end of an even alternating path from a free left vertex. Flipping that path keeps the matching size and leaves the chosen vertex free. Paths in different rows are disjoint. $\square$

Fix this cover before identifying the missed triangles. Changing the matching later does not change $L,N$ or the spoke cover.

## 4. One representative per exceptional edge

For each edge of $J$ lying in a missed triangle, choose one such triangle as its representative. Restore each of these edges once in the spoke cover. Lemma 1 shows that this meets all missed triangles. We now count how many representative triangles can enter the packing.

**Lemma 3.** Suppose there are $s$ representatives sharing no edge with another representative, and $t$ pairs sharing an edge. Then exactly $s+2t$ bases were restored. Some matching of size $p'\ge p-s$ in $B$ avoids all three left vertices of each of $s+t$ edge-disjoint representatives.

*Proof.* Call the two endpoints of a representative's edge of $J$ its designated heads for this argument. Distinct representatives have disjoint pairs of designated heads. Two representatives can share an edge only if each one's third head is a designated head of the other. In particular each can share an edge with at most one other. This proves the count.

The two members of a sharing pair cannot both be transitive. A transitive member has its sink at its third head by Lemma 1. If both were transitive, their common edge would point in opposite directions, impossible for a dropped base. Keep a cyclic member of each pair. Keep all isolated representatives too. These $s+t$ triangles are edge-disjoint.

For each kept cyclic member of a pair choose all three sources. They lie in distinct rows among the four designated heads of that pair. For each isolated representative choose one outgoing source at each designated head, possible by Lemma 1. All chosen rows are distinct across the full list. By Lemma 2 a maximum matching leaves those sources unmatched. For each isolated representative remove the matching edge at its one remaining source, if any. This loses at most $s$ edges and proves the claim. $\square$

## 5. Accounting

Let $g$ count the free incoming legs among the $p'$ selected pairs and $m'$ the sum of matching numbers in the revised row lists from these pairs. The local comparison packing is valid for any matching in $B$. Its count before inserting the new head triangles is

$$
w+(q-h)-(p'-g)+p'+m'=q-D+g+m',
$$

where $w,h$ count designations and blocked owners and $D=h-w$. All three bases of every kept representative belong to blocked owners and none is used by a selected alternate. Designated contacts and contacts in the revised rows use no head edge. The $s+t$ edge-disjoint head triangles therefore increase the packing by that many. The bound in $F$ gives

$$
g+m'+s+t\le D.
$$

The spoke cover still uses a vertex cover of size $p$ in $B$. The base cover omits only $p'-g$ displaced allowances. With $r$ unexposed misses and $k$ live rows, the resulting costs satisfy

$$
C_{\mathrm{spoke}}\le 2q-D-r+k+p+2r+s+2t,
$$

$$
C_{\mathrm{base}}\le 2q-D-r-(p'-g)+2m'-k.
$$

The sum is at most

$$
4q-g+(p-p')+s+2t-2(s+t)\le4q-g,
$$

since $p-p'\le s$. This proves the proposition.

## 6. A graph with two missed triangles

Use exactly the native triangles, ordinary labels and matching labels in the following list. Uppercase letters denote tips. There are no further edges.

~~~text
native     abR bcP acV adS bdT ceW bfA cgB ahC ehD fyE gyF fzI gzJ
ordinary   RS PT VW AE EI BJ FJ CD
matching   ST AR BP CV DW EF IJ
~~~

All three required ranks are 14, as independently computed by [the checker](check_heads.py). Each tip has precisely its two native head neighbors, so there are no alternates. Every matching label has one hard contact on two nonidle owners. Each designation is eligible throughout. After all seven are made, all fourteen owners are blocked and supported. Each ordinary contact lies in its own live row among $a,b,c,f,g,h$, with a unique head on its label. Neither unexposed misses nor bipartite pairs occur.

The only exceptional edge is $ab$, from $a\to d,b\to d$ on labels $RS,PT$. All bases drop. The missed head triangles are exactly the directed cycle $abc$ and the transitive triangle $abd$. Buying $ab$ increases the cost from 27 to 28 and covers both. The seven matching contacts, $aRS,bPT,cVW,fAE,gBJ,hCD$ and $abc$ form a packing of size 14 in $F$. This realizes the extra triangle used in the proof. The script checks all packing and cover edges. The example illustrates a true failure of the unmodified spoke cover inside the larger class. The universal inequality rests on Lemmas 1–3 and the cost estimates.

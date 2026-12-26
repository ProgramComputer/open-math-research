# Independent review of the two-deletion marking argument

26 December 2026. Agent-assisted review of [the proposed theorem](after-center.md), draft SHA-256 `b15416bbdc1a23b08ccce42fcc39d4ba9ef2d64b08d5a2ae0b8b187c4001fdcd`. I read the proof and the [marking](marking.md) and [odd-wheel](odd-wheel.md) arguments independently. I found no mathematical gap in Theorem 1, Corollary 9 or the separating example. Lemma 7 admits a shorter proof below.

## Scope

I compared the edge conventions with the authorial restatement by Aparna Lakshmanan S, Csilla Bujtás and Zsolt Tuza, [*Induced cycles in triangle graphs*, v3, Conjecture 1, p. 6](https://arxiv.org/pdf/1410.8807v3#page=6) and [§3.3, p. 23](https://arxiv.org/pdf/1410.8807v3#page=23). The publisher page for [Tuza's 1990 paper](https://doi.org/10.1007/BF01787705) was inaccessible in this review. Taking the upper bound on the number of edge-disjoint triangles to be the actual maximum gives exactly the inequality used here.

The theorem constrains every subgraph-minimal failure for each eligible ordered pair $x,z$. It forces the edge $xz$ and the marking of every common neighbor after both deletions. The conclusion allows other vertices to remain unmarked. There is no proof here that every failure has a suitable pair with an unmarked common neighbor. Thus this is a partial result. I made no novelty assessment or Lean or Rocq check.

## Tightness, deletions and the first exchange

The active set is fixed in $H$. In every subsequent base graph each active link remains bipartite and each triangle meeting an active vertex has at least two. Every restored base edge belongs to $H$. These facts apply even to graphs obtained by deleting individual edges. All remainders are proper subgraphs of $G$, so the factor-two bound applies to each.

In a tight remainder $B$ a drop in packing after deleting one or two edges would reduce the covering number by at least two. One edge cannot do that. In the two-edge case adding both back to a minimum cover after deletion would give a minimum cover of $B$ containing both. The uses of joint avoidance satisfy this test.

**Lemmas 2 and 3.** A missing $xz$ gives a bipartite full link and an immediate reduction. If $y$ is exposed, deleting $yz$ as well as $x,M$ frees $xyz$. Paying $xz,yz$ handles the extra deletions. A drop in matching number after paying $M$ would save one edge on the remaining link by König's theorem. This gives two edge-disjoint maximum matchings, both saturating $y$. Choosing one leaves the other partner edge present. The initial equality follows from

$$
2\nu(G)+1\le\tau(G)\le\tau(R)+2|M|+1\le2\nu(R)+2|M|+1\le2\nu(G)+1.
$$

The payments at $x$ cover every triangle there without relying on $yt$. Restoring $yt$ therefore raises the cover number by one. Replacing $xyt$ with $xyz$ needs only $yz$ from $R$, giving the claimed packing comparison.

An active vertex $w$ missing a spoke and distinct from $t$ is also distinct from $y$. Its two full links differ by at most the edge $yt$. A gain of one yields an old maximum matching missing both endpoints. The tight remainder can avoid $yz$ and then admit $wyt$ in addition to the matching triangles in $R^\ast$. Hence the two matching numbers agree. The same saving argument as above supplies a maximum matching avoiding the protected edge if necessary. Its other endpoint has a spoke and cannot be the deleted $w$. Paying for the enlarged link works for $B+yt$, while its packing comparison uses $B+yt-yz$. The matching contains no edge at $z$. This preserves the exchange, and the vertex count decreases.

At termination, restoration must create a triangle. In the sole case where only $ytz$ is new and there is no old base triangle through $y$, the protected neighbor $u$ permits packing $yuz$ and paying $yz,uz$. Deleting $y$ and $uz$ loses only triangles hit by those payments. Tightness forces a minimum cover containing $yz$.

**Endpoint observation.** Minimality concerns the number of vertices among the exchanges with the conclusion of Lemma 3. Each later use deletes at least one center and preserves the required active spokes. Without a base triangle at $u$ after restoration, the cover increase forces the new triangle $uvz$. Both spokes exist and neither can occur in any minimum cover before restoration. If $u$ were in any old triangle the preceding exact reduction at $u$ would contradict this. This excludes triangles through $u$ while allowing base neighbors without spokes.

## Matching and switching checks

When both centers are active, the enlarged links place the common neighbors on one side in each bipartition. The alternating path cover includes every mandatory vertex on that side. The old link edge sets are disjoint by the four-clique obstruction in $H$. Since $yt$ is missing in $R$, their packed triangles do not share edges even when the matchings share vertices.

**Lemma 4.** For active $t$ without $tz$, common exposure saves one payment in the tight graph $R^\ast$. Otherwise the two covers handle $L$ and the $2(r+s)+1$ payments to $R+yt$ force equality for every pair of maximum matchings. The switch at $y$ uses $yz$ in $R$. Deleting both centers has removed the exceptional $t$, so the endpoint observation applies to every active endpoint of $M$.

Every positive-degree vertex can be saturated by some maximum matching, by replacing its neighbor's matched edge if necessary. Thus each nonisolated vertex of $T_y$ has a spoke. A spoke-bearing exposed vertex would allow another triangle in $R$ by single-edge avoidance. Any extra link edge therefore survives in $D$ with two spokes and a matched active endpoint, which is impossible. For $v\in W_t$, the two new triangles $ytv,uvz$ use $tv$ free of $N$ and $uv$ freed from $M$. One spoke is automatically unused and the other can be avoided. Once $W_t$ is empty, the saving of $r$ forces $r=0$. Now no packing in $R$ uses any edge at $y$, so avoiding $tw$ suffices to append $ytw$ in $R^\ast$.

**Lemmas 5 and 6.** In the equal-rank case the single-center remainder has the same equality and saturation properties. The switch at $wu$ needs $wt$ and two spokes. One spoke lies in no triangle, and the other cannot lie in a minimum cover, so the joint avoidance test applies. With $L$ empty, nontriviality forces $r>0$ and the matching payments and $yz$ suffice.

For an active exposed $w$, the enlarged matching in $R^\ast$ gives a smaller exchange by switching to $ywz$ in $R$. A base triangle through $w$ in $R-y$ lost to $M$ would have its other two vertices matched to each other, creating a four-clique with $y$. In the proposed switch involving $ywc$, the edge $wc$ survives in $B$ and belongs to no triangle there. Its endpoint $c$ misses $z$, hence is inactive. Its partner $v$ exists by maximality and is active. The two remaining exterior edges $vz,tz$ can be avoided because no minimum cover contains $tz$. The three replacement triangles share no edge. This leaves only $ywz,wtz$ at $w$ in $R$. The two-member saving and the singleton cover then work as written. An inactive exposed vertex makes $t$ active.

**Lemma 7.** Deleting $w$ from the second link lowers its matching number by exactly one. A single augmentation cannot saturate two previously exposed vertices on the same side, so $K_t'$ can contain all of $W_y$ except $w$. Both packing extensions in the draft have the stated exterior edges. In the branch with $zw$ present, deleting it loses no active spoke. The resulting exchange contradicts the endpoint observation directly, since the target would need its missing spoke.

There is a shorter argument for both branches. Keep $zw$ whenever present. Extend a cover of $D'$ to $R+yt$ by paying $M,N'$, both link covers, and $yz,tz,tw$. Every old base triangle at $t$ through $w$ meets $tw$, as does $ytw$. Every other restored base triangle meets a link payment. The spokes at the centers cover the remaining triangles there. The cost is $2p-1$ regardless of $zw$. Since the extension to $R^\ast$ uses only $uz$ in $D'$, we get

$$
2(k-p)+2\le\tau(D')\le\tau(D'-uz)+1\le2(k-p)+1.
$$

This removes the second extension, the case split and the appeal to the fixed-target descent.

**Lemma 8.** The switch $tuv$ to $tuz$ keeps $ytw$ because $N$ misses $w$. Applying the endpoint observation for every maximum matching of $T_t-w$ forces spokes on its nonisolated vertices and degree one at its nonisolated active vertices. In a star, switching $uv$ to $av$ removes only $av$ from $D$. Any old base triangle $avb$ would force $b$ active and leave $abz$ in the switched graph. The unique triangle $avz$ gives a minimum cover containing $vz$ by deleting $a,vz$ and paying $az,vz$, a contradiction.

Upon restoring $w$, any neighbor of an inactive $w$ is active and matched. The edge from $w$ survives in $D$. Hence a spoke at $w$ forces isolation. For $s>0$ isolation saves the entire cost of $K_t$. Otherwise paying $tw$ alone in its place forces $s=1$. Maximality and bipartiteness give exactly the two-edge path plus isolates. Its mandatory middle vertex is outside $L$ by the four-clique obstruction. Only $w$ can lack a spoke among the nonisolated vertices. Thus $K_y$ handles the rest of $L$, allowing omission of $yt$. For $s=0$ the extra triangle $tbz$ is disjoint from $ytw$ precisely when $b\ne w$. Applying this for each exposure gives the two cover cases of the draft, each costing $2p$.

## Corollary and separating example

The link conditions pass to arbitrary subgraphs retaining the named vertices. Omitting $x$ leaves the earlier odd-wheel theorem applicable if $z$ survives. Omitting $z$ permits the ordinary link reduction at $x$ or at any vertex if both are absent. When both survive, minimality makes $xz$ lie in a triangle and the initial mark set is empty.

I reconstructed the example from its edge list. The link at $u_i$ before replacement is the path

$$
b_{i-1},u_{i-1},a_i,b_i,u_{i+1},a_{i+1}.
$$

The links at $a_i,b_i$ are three-vertex paths. In each link, placing all copies of a vertex on its original side preserves the bipartition. The link at $x$ in $G-z$ is a blow-up of the four-cycle. In $G-z$, $x$ closes the middle four vertices of the displayed path to a five-cycle. The cycle copies mark every other vertex in one round. For any other deletion, or none, every remaining vertex outside $z$ lies in a surviving base triangle, using $u_i a_i b_i$ or $x u_i u_{i+1}$ with available copies. Each such triangle with $z$ gives a four-clique, including a wheel centered at $z$ itself. Thus the previous group criterion cannot start. The wheel needs four colors and the universal vertex needs a fifth. Alternating two colors on the cycle classes, using a third for $x$ and all $a_i$, a fourth for all $b_i$ and a fifth for $z$ attains this bound.

A separate direct check for $2\le m\le6$ verified these links, all choices of a first exception including none, and the coloring. For $m=2$ it found 26 vertices, 129 edges and 216 triangles. The proof for every $m\ge2$ is independent of this check.

## Readability

The progression from missing spokes to two links and the final example explains why the second deletion helps. For a standalone version, define a base neighbor explicitly as a neighbor other than $z$, state that active labels stay fixed, and call the two matchings in Lemma 2 **edge-disjoint** since both cover $y$. Spell out the first equality chain and the single-edge matching replacement used to saturate a nonisolated vertex. In Lemma 6 say directly that $yvc,ywz$ are replaced by $ywc,yvz,wtz$. The main opportunity to reduce complexity is the common argument for both branches of Lemma 7 above. These are exposition suggestions. No repair to the mathematical conclusion is needed.

**Response.** The argument now includes the recommended definitions, equality and switching details. Lemma 7 uses the shorter proof from this review.

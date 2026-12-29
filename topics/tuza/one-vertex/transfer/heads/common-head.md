# Allowing a common head to be a sink

Proposed extension for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Agent-assisted research developed while reviewing the star argument. See the [independent review](common-review.md). No Lean or Rocq verification.

Use the setting of [the exceptional pair argument](matching.md), Sections 1–3, **without** the requirement that $J$ be a matching. Keep the restrictions on the owner of each edge in $J$ and on paired supports. Perform the designations, make the payments at unexposed tips, remove marked sources, and take the alternating-path minimum cover of $B$. Call a triangle of heads *missed* when all three bases were dropped in this initial spoke cover. Orient each dropped base from the row of its supported owner to the other head.

**Proposition.** If all missed triangles contain a common head $a$, then $\tau(F+xU)\le 2q$. There is no requirement on the direction of the two edges at $a$.

The difficulty is a triangle $ayz$ with $y\to a$, $z\to a$ and $y\to z$. The comparison packing needs to free two sources in row $y$. We show that when this costs a pair, the two sources can often pay to restore $az$ in the spoke cover. Once those restorations are made, the remaining conflicts fit in one bipartite graph together with the original matching in row $a$.

## 1. Accounting and a local change of cover

Use the two costs from [the local designation argument](../local/local.md), Theorem 4, with the local rank exchanges from [the review](REVIEW.md), Section 2. Those exchanges needing the distinct-label condition use it on a receiving base or an unexposed owner. An exceptional base is neither. Its tip is exposed and has only its own two head neighbors. The ordinary contacts defining activity for payments below are internal, with both tips exposed.

Write $p_i$ for the matching size in row $i$ of $B$, and $p=\sum_i p_i$. The original minimum cover pays $p_i$ in each row. We may change the spoke cover and use a different comparison matching of size $p'$ in the original $B$. Suppose $t$ edge-disjoint missed triangles have all their sources avoided by this comparison matching. As in [Section 5 of the exceptional pair argument](matching.md#5-accounting), those triangles can be added to the comparison packing. In particular, with $m'$ the sum of matching numbers of the revised row graphs and $g$ the number of free incoming legs, we have $g+m'+t\le D$.

If the spoke cost increases by at most $c$ and we improve the base cost estimate by $e$, the sum is at most

$$
4q-g+(c-e)+p-p'-2t.
$$

Here the estimates use the allowance of one unit per unblocked owner in the original spoke cover, whether spent or not. It will suffice to show $c-e+p-p'\le 2t$.

**Lemma 1.** In any live row $i\ne a$ one can restore a prescribed dropped base of that row at no net increase in $c-e$ in either of these circumstances.

1. $p_i\ge 2$.
2. $p_i=1$ and an unblocked exposed idle owner at a designated tip has a request in row $i$.

These changes can be made in different rows at once, using a distinct idle allowance in each application of the second case. The comparison matching may still be chosen in the original $B$.

*Proof.* Write $H_i,H'_i$ for the original and revised row graphs of remaining legs, with matching numbers $m_i,m'_i$. Each original edge remains, so $m'_i\ge m_i$. In any triangle-free graph of matching number $m\ge1$, choose an endpoint of each edge of a maximum matching that has no unmatched neighbor. Such a choice exists because two different unmatched neighbors give an augmentation and a common one gives a triangle. The matched vertices cover every edge, and any independent set of chosen endpoints can be removed from that cover. Thus $2m-1$ vertices suffice, and $2m-2$ suffice if $m\ge3$ since among three chosen endpoints some two are nonadjacent.

If $m_i\ge3$, simply restore the prescribed base for one unit. In the base cover, $H'_i$ saves one unit beyond the usual $2m'_i-1$, for every comparison matching.

If $m_i\le2$, change only the spoke cover. In row $i$ keep all bases, omit its spoke, its active-leg purchases at supported blocked owners and its payments for $B$. Buy instead a vertex cover of $H_i$ with at most three vertices. The supported active legs had been exchanged one for one against their bases, with retained bases charged separately. This change therefore costs at most $3-(1+p_i)$, even before removing any charges for marks. All unblocked payments are kept for now. Internal contacts with two blocked owners are met by the row cover and those with an unblocked owner are covered as before. An alternate in another row still has its same-row requested leg or the paid unblocked active leg on the other side. In particular we have kept the unblocked active payments that justify omitting bipartite edges in the definition of $B$.

In case 2 omit the specified idle allowance from the spoke cover as well. The owner has no internal active leg. Its tip is on a designated matching label, which is paid. Requests on its paid leg all come from row $i$, now keeping all its bases, and there is no opposite request. Payments at unexposed tips already meet all contacts involving those tips. The omission therefore saves the required unit. This argument never changes the comparison matching or the ordinary base cover, except for its improved row estimate in the first paragraph. $\square$

## 2. Reduce the link graph

On the other heads draw a link edge $yz$ for each missed triangle $ayz$. Call a vertex $y$ incoming if $y\to a$ and outgoing if $a\to y$. Orient the link edges by their own dropped bases. Restoring $ay$ covers every link edge at $y$. A matching of link edges gives edge-disjoint head triangles. We retain the original graph $B$ and the initial alternating reachability sets throughout this reduction.

First restore $ay$ for every incoming $y$ with $p_y\ge2$, using Lemma 1. Ignore the link edges now covered.

Call a remaining link edge *good* if the sources of its triangle **outside row $a$** can all be left free by maximum matchings in their rows. Choose any maximal matching of good edges, of size $u$. Restore the two bases at $a$ of each chosen triangle for at most $2u$ units in total. Discard all link edges incident with those endpoints. For the comparison packing use the $u$ chosen triangles. Their peripheral rows are disjoint, so their sources outside row $a$ can all be freed simultaneously.

**Lemma 2.** Each remaining link edge $y\to z$ has an incoming tail $y$ with $p_y=1$. In row $y$ of $B$ the only nonisolated left vertices are the sources of $ya,yz$, and both are adjacent to the same single target. In particular each such tail has outdegree at most one in the remaining link.

*Proof.* A dropped source can individually be left unmatched by a maximum matching in its row, by the alternating-path lemma. A link edge $y\to z$ has at most one source per peripheral row unless $y\to a$. Thus this last orientation is necessary for the edge to fail to be good. Now $p_y\le1$ by the first restorations, and $p_y=0$ would cause no loss. Since both sources cannot be left free, every edge of this row of $B$ uses one of them. Since either can be left free, both have a neighbor. Two distinct right neighbors on the two sources would give a matching of size two. This proves the assertion. $\square$

**Lemma 3.** If $y\to z$ remains and $z$ is incoming with $p_z=1$, restore $az$ at no net cost. This can be done simultaneously for all such $z$.

*Proof.* By Lemma 2 the sources of $ya,yz$ share a target $yfP$ in row $y$. Thus both $aP,zP$ exist and are inactive by the definition of $B$. The blocked owner at $P$ is $yfP$, with $f\notin\lbrace a,z\rbrace$ by base uniqueness. The source of $za$ is blocked too, so its own tip cannot be $P$ since there is at most one blocked owner at a tip. Thus $zaP$ is an alternate. The source of $za$ has requested $zP$. The local exchanges give a packed leg $zP$, whose owner is idle because $zP$ is inactive. That owner is unblocked, as $yfP$ is the only blocked owner at $P$. The tip $P$ is designated. Lemma 1 now applies in row $z$.

Choose just one predecessor $y$ for each such $z$. Different $z$ have different chosen $y$ by Lemma 2. The corresponding targets have different tips by uniqueness of the blocked owner and its remaining row at a tip. The idle allowances are distinct. $\square$

Discard the link edges covered by Lemma 3. Every remaining edge $y\to z$ now goes from an incoming vertex $y$ with $p_y=1$ to an outgoing vertex $z$ or an incoming vertex $z$ with $p_z=0$. These sets of tails and ends are disjoint. In particular the remaining link graph is bipartite.

## 3. Add the remaining link edges to row $a$

Restrict row $a$ of $B$ to the reached left and reached right vertices in the initial alternating search. Let $b_0$ count these right vertices. The matching there has size $b_0$, and the original cover paid for exactly those right vertices in the reached part. Keep the matching and left payments on the unreached part. No edge leaves the reached left side for the unreached right side.

Delete from the restricted graph all left sources on the $u$ selected triangles. They were reached because they were dropped, and their bases at $a$ have already been restored. Add one new right vertex for each remaining tail $y$. For each remaining link edge $y\to z$, join this right vertex to the following left vertex.

- For outgoing $z$ use the existing reached source of $az$.
- For incoming $z$ with $p_z=0$ use a new left vertex indexed by $z$, shared by all edges ending there.

Take a maximum matching and minimum vertex cover of this augmented bipartite graph, both of size $b_1$. Write $v$ for the number of new link edges in the matching. Use the new cover in place of the old $b_0$ payments. An original right vertex buys its target leg, an original left vertex retains its base, and a new vertex retains the base joining its head to $a$. This covers all original bipartite obligations and all remaining missed triangles. Thus

$$
c-e\le 2u+b_1-b_0.
$$

The new matching edges give $v$ link edges disjoint from one another and from the first $u$ edges. Select their head triangles as well. In row $a$ use the $b_1-v$ matching edges from the original restricted graph alongside the unreached matching. Every required source in that row was deleted or matched to a new right vertex. For each of the $v$ new triangles we may discard the single matched pair in its tail row, freeing both required sources there. Its other peripheral head is outgoing or has row matching size zero. The rows of different selected link edges are disjoint outside $a$. Together with the maximum matchings chosen for the good edges this gives

$$
t=u+v,\qquad p'\ge p-b_0+(b_1-v)-v.
$$

Consequently $c-e+p-p'\le2(u+v)$, which proves the proposition. $\square$

Every modification is local to the rows of heads on the missed triangles. The same proof works on vertex-disjoint groups of missed triangles with separate common heads. For Lemma 3 the chosen predecessor rows are still distinct across groups. No assertion is made for general intersections of missed triangles or unrestricted matching transfer.

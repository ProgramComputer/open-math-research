# Allowing paired supports in the path reduction

Partial strengthening for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. See the [independent agent-assisted review](paired-review/review.md). No Lean or Rocq coverage.

## 1. Statement and strategy

Use [the path reduction](paths.md), including the one-leg hypothesis for owners at exposed tips and the requirement on exceptional edges in item 1 of its statement. **Delete item 2**, the paired-support exclusion. In particular $abR,ahS,bhT$ may be native triangles with $R,S$ exposed, $aRS$ ordinary and $aT$ present. This pattern can prevent a request on $aT$ from being packed, as in [the rank-three example](../heads/REVIEW.md#5-exact-examples-and-limits).

**Theorem 1.** Under the remaining hypotheses one can still construct $H\subseteq F[U]$ with

$$
2\tau(F+xU)\le4q+\tau(H)-2\nu(H).
$$

Thus the transfer holds whenever every subgraph of $F[U]$ satisfies Tuza's inequality. No bound on the number or overlap of paired supports is assumed.

The collision at $bhT$ affects both alternates $abT$ and $ahT$. Buying $aT$ deals with both. Another assigned witness at either source usually pays this leg already. When neither source has another witness, the contact $aRS$ is isolated among the chosen contacts. If both its owners are listed, the isolated edge relaxes the ordinary row estimate. If one is unlisted, exchanging that owner's native triangle for $aRS$ in the comparison makes its base available to drop. This funds the extra leg purchase.

## 2. Requests that do not need a paired-support hypothesis

Use internal activity and the assignment policy of [Section 2 of the path reduction](paths.md#2-initial-procedure-and-invariants). In addition, **support both endpoint owners of every assigned contact**, including unblocked ones. Keep every assigned contact at an owner as a possible witness. Issue requests as follows.

For the alternate $abT$ of $abR$ with assigned witness $aRS$ and partner $ahS$, call this witness *clean for the alternate* if there is no native owner $bhT$. Issue the request on $aT$ whenever at least one assigned witness is clean for it. Do this even when the source is not available to start a path. Reprocess the endpoint owners of every new assignment. These requests are permanent.

**Lemma 2.** All the request and payment conclusions of Lemma 2 of the path reduction hold for the issued requests, including the unexposed cancellations and marks.

*Proof.* For each request use one clean assigned witness. In [the rank exchanges](../heads/REVIEW.md#2-rank-exchanges) steps 2, 3 and 4 exclude the native owner $bhT$ only for the source $abR$, witness partner $ahS$ and alternate $abT$ then being considered. Step 4 uses this also for its second request. Cleanness gives exactly these exclusions. Choosing different assigned contacts for different requests causes no conflict. Two requests on opposite legs would require one label assigned at two different heads. The unexposed uniqueness of a requesting source uses base uniqueness, independent of which clean witness was chosen. All issued requests have exposed source and partner. The other exchanges use no paired-support assumption. The payment proof therefore applies unchanged to these requests. $\square$

Consider now an assigned $aRS$ with the collision $abR,ahS,bhT$ and $aT$ present. The three tips are distinct by uniqueness of packed legs. Each of $abR,ahS$ has an alternate at $T$. If one of these owners has another assigned contact, its witness partner has a different other head by base uniqueness. This second witness is clean at $T$, since the owner of $bT$ or $hT$ is already $bhT$. Thus there is an issued request on $aT$.

**Lemma 3.** In this case, that issued request cannot be cancelled by the unexposed procedure.

*Proof.* Suppose the clean request comes from $abR$. Cancellation would require an unexposed receiving owner $acT$, with a missed opposite contact $cTV$ and partner $cdV$. Step 3 of the rank exchanges, using the clean witness, forces the owner $dbT$. Thus $d=h$. But $a\to h$ via $aRS$ and $c\to h$ via $cTV$ have distinct labels since $T$ differs from $R,S$. This would force $acT$ to be exposed by the exceptional-edge hypothesis. Interchanging $b,h$ gives the other case. $\square$

Hence for **either** alternate the requested leg has all the usual guarantees. At an unused unsupported target we still put the alternate of the actual available source into the bipartite graph, independent of which endpoint issued the request. If its opposite leg is inactive the usual right payment will then apply. At an unexposed owner Lemma 3 ensures actual payment, even if the requesting partner did not drop its own base.

Call the collision *unresolved* if at the stage under consideration both endpoint owners of $aRS$ have just that one assigned contact. There is at most one such collision for a given assigned contact, since $bh$ has a unique native owner. We will account for buying $aT$ directly whenever its row drops bases.

## 3. Extra available sources

Run the permanent and provisional procedure of [the path reduction](paths.md#3-the-paths-and-the-row-lists), with the following precise changes. We use the word *listed* for an owner whose leg is on the permanent lists, before any provisional choices. As before, an unsupported blocked owner can be a target. A permanently displaced owner is supported and listed in a live row. All previously established row edges persist. Both endpoints of an assigned contact have active legs. At a blocked endpoint the active leg is the remaining one and the owner is supported, so the leg stays listed. Extra assignments made by a promotion join two permanent displacements, so both endpoints are then listed.

For each unresolved collision in a live row with exactly one listed owner, say $abR$, give the other owner $ahS$ an extra place among the available sources. Call $ahS$ a *sponsored owner*, with sponsoring contact $aRS$. Here $abR$ must be blocked, since extra assignments between displacements have both endpoints listed. The sponsored owner is unblocked and has no permanent displacement.

Make these additions before constructing the provisional graph in each round. A sponsored owner remains in this category even if it later acquires another assignment, until it becomes blocked or permanently displaced. On that event remove it from the sponsored category. It is now an ordinary listed source at its original head in a live row. If it had already supplied a permanent step, keep that step. For counting, reserve one purchase for each final sponsored owner whether or not the original collision is still unresolved.

**Lemma 4.** At all stages a sponsored owner has a distinct sponsoring contact. Its blocked partner is listed, has only this one assignment and is isolated in the permanent ordinary rows.

*Proof.* On entry both endpoint owners have just that assignment, so there is no duplicate. Every internal label touching the blocked partner was already assigned before this entry. No future extra assignment can involve the tip of this supported blocked owner, because it cannot become a target. Thus its unique assignment persists. A row edge there would have to be assigned to this contact by Lemmas 3 and 4 of the path reduction. The leg at its sponsored partner is unlisted. This excludes the edge. If the sponsored partner later acquires a second assignment, it cannot qualify for another sponsorship. $\square$

At each stage the candidate sources are the following owners without an outgoing permanent step.

1. Supported blocked owners in live rows.
2. Permanently displaced owners.
3. Sponsored owners.

The matching graph uses **every** alternate from these sources to a remaining leg of an unused unsupported blocked target in its row, provided the incoming second leg is inactive. In particular this test does not require an issued request on the first leg. An actual step uses only the alternate, the blocked target and the status of its incoming leg. These facts suffice for its packing exchange even without that request.

Take a maximum matching and promote exactly as before, including simultaneous promotions. Unused unsupported targets are isolated in the permanent lists. The proofs of Lemmas 3 and 4 of the path reduction use assignments and the one-leg restriction but no request exchange. They apply without change. In particular an edge joining two newly displaced legs can be assigned as before. New assignments cause both endpoints to issue any newly justified requests. Close the designations and assignments before the next matching round.

A previously sponsored owner might itself be displaced in a later step. Thus the selected steps need no longer form paths alone. They use distinct source owners and distinct target tips, which will suffice. Every previous source keeps its listed or sponsored status in a live row. A promotion uses a new target tip, so the process terminates. If a final *provisional* step displaced a sponsored owner, it would put both legs of the sponsoring contact on the temporary lists. Its blocked endpoint cannot be a target. This would force promotion. Hence no final provisional displacement is a sponsored owner.

## 4. The count and the rows that need one more saving

Write $p,g,l,D,k,m,r$ as in the path reduction, with $p$ permanent steps, $g$ free incoming legs and $l$ final provisional pairs. For each live row $i$ write

* $N_i$ for the number of supported blocked owners there,
* $P_i$ for the number of permanent displacements with listed leg there,
* $s_i$ for the number of final sponsored owners there,
* $o_i$ for the number of outgoing permanent steps with source in this row, and
* $A_i$ for the number of available sources before applying the final bipartite vertex cover or marks.

The three kinds of source owner are disjoint. Every permanent step has a distinct source still in one of them. Therefore

$$
A_i=N_i+P_i+s_i-o_i,\qquad
\sum_i A_i=\sum_i(N_i+s_i)-g,
$$

since $\sum_i P_i=p-g$ and $\sum_i o_i=p$. This argument includes cycles and changes of category.

Let $z_i$ count the final unresolved collisions in row $i$ with **both** owners listed. Their ordinary row edges are isolated components. Indeed both incident owners have only this assigned contact and every incident row edge would give an assigned contact, by the blocked rule or by assignment at promotion. When new designations create a row edge at an old displacement, the contact also receives the assignment. On that label a blocked owner at the displaced tip is unsupported and cannot have an assigned contact. The newly blocked endpoint is therefore the only possible supported blocked endpoint, with active leg in the row edge.

Let $m_i,b_i$ be the ordinary matching and vertex-cover numbers in the final row. If an edge remains after removing the $z_i$ isolated components, then

$$
b_i\le z_i+2(m_i-z_i)-1=2m_i-z_i-1.
$$

Otherwise $b_i=m_i=z_i$. In this second case call the row *special*. Write $Z=\sum_i z_i$ and let $j$ be the number of special rows. Thus

$$
\sum_i b_i\le2m-k-Z+j.
$$

## 5. Two covers

Use the spoke cover from [Section 4 of the path reduction](paths.md#4-spoke-cover-and-the-residual-graph) with the new available sources and requests. Initially buy the $k$ spokes, $\sum_i N_i$ active legs of blocked owners in live rows, and $p$ original legs at permanent targets. Use a minimum vertex cover for the final provisional graph, costing $l$. Drop the bases of all available sources except left payments and marks. The active legs of sponsored owners and displacements have unblocked allowances. In each live row pay one unit per final sponsor and per doubly listed unresolved collision. This buys all needed $aT$ directly for unresolved collisions. A previously unresolved collision with another assignment now has the protection in Lemma 3.

The ordinary coverage checks are unchanged. For an alternate of a dropped base use its own issued request, the partner's protected request in Lemma 3, or the direct payment, as appropriate. In the first two cases the bipartite obligation on an unused unsupported target applies to **the dropped source itself**. Before the special-row changes and the final head-triangle repair the estimate is

$$
2q-D-r+k+p+g+l+2r+Z.
$$

Indeed the $\sum_i s_i$ additional payments cancel against extra available sources by the count in Section 4.

**Lemma 5.** Each special row saves at least one unit against this estimate, independently of the others.

*Proof.* In row $i$ keep all bases. Omit its spoke, its $N_i$ active-leg purchases, the direct charges $s_i+z_i$, the provisional vertex-cover charges in the row and its marked-source charges. Continue to pay every permanent target at its original remaining leg. Omit the $P_i$ unblocked active-leg allowances of permanent displacements with listed legs in this row. These displacements lie at designated tips. Cover the ordinary row graph with $b_i=z_i$ purchases.

Internal ordinary contacts involving removed permanent-displacement allowances or blocked legs of this row are covered by that graph, except contacts with other paid legs. A removed target leg is not needed for this check by the unsupported-tip property, and its permanent payment was kept in any event. No provisional displaced allowance is removed from this spoke cover. Every omitted permanent-displacement allowance can cover only an active or requested leg at head $i$. No other row can request that leg. If it served as the opposite active leg in an alternate from a different row, the alternate's own requested leg at the same tip is paid. Indeed that tip is a permanent target. A blocked requested leg there is its paid remaining leg. An unblocked requested leg at the other head belongs to a different owner, since otherwise the alternate would be the native base at this tip. No second permanent displacement occurs at that tip. A direct collision payment for a dropped source in the other row is also unchanged. External payments persist. Hence these switches do not interfere.

Before this change, counting the full availability discount and leaving mark and provisional charges aside, the row contributed

$$
N_i-A_i+1+s_i+z_i=1+z_i-P_i+o_i.
$$

The new contribution is $b_i-P_i=z_i-P_i$. This saves at least one unit. $\square$

Let $H$ consist exactly of the bases still dropped. Cover its triangles for $\tau(H)$. The resulting bound for the spoke cover is

$$
2q-D-r+k+p+g+l+2r+Z-j+\tau(H).
$$

For the base cover use the original permanent and provisional displacement allowances as in [Section 5 of the path reduction](paths.md#5-base-cover-and-simultaneous-packing-comparison). Keep the ordinary payment of every sponsored owner. The row-cover bound of Section 4 gives

$$
2q-D-r-p+g-l+2m-k-Z+j.
$$

## 6. Comparison packing

Take the designated contacts, all unblocked native owners except the permanent displacements and final sponsored owners, the $p$ permanent alternates and all final sponsoring contacts. Each sponsored owner removed one native and contributed one contact, so there are $q-D+g$ triangles so far.

All permanent bases were supplied by distinct blocked, permanently displaced or sponsored owners. These natives were all omitted. Even a cycle of such steps uses no repeated leg. The original remaining legs and incoming second legs lie at distinct target tips for distinct steps. A sponsoring contact uses the isolated active leg of its supported blocked partner and the active leg of its sponsored owner. Neither leg can be a permanent incoming leg, which must be inactive. Neither can be an original target leg, which requires an unsupported blocked owner. Neither is consumed by a designation. Different sponsoring contacts have disjoint endpoint owners by Lemma 4 and distinct assigned labels.

Maximum ordinary row matchings add $m$ contacts. They do not use a sponsoring contact's label. At its blocked endpoint the unique list entry is isolated and the other endpoint's sponsored leg is unlisted. The other permanent list entries are free just as in the path reduction. Finally every dropped base is the base of an available source and is free, so a maximum packing of $H$ can also be added. Thus

$$
g+m+\nu(H)\le D.
$$

Adding the two cover estimates gives

$$
2\tau(F+xU)\le4q-2D+2g+2m+\tau(H)
\le4q+\tau(H)-2\nu(H).
$$

This proves Theorem 1. $\square$

## 7. Reproduction and examples

Use Python 3.10 or later with assertions enabled and the same [rank routine](../local/rebuild.py) as in the path checks. Run from this directory.

~~~sh
python3 -B paired.py | diff -u paired.txt -
~~~

An empty difference reproduces the [recorded output](paired.txt). The [checker](paired.py) extends the earlier [path checks](paths.py) with clean requests, both-endpoint support, sponsorship changes, the row switch and the modified packing. It checks the original edges, rank equalities and hypotheses first. Then it constructs the two covers and simultaneous packing under twelve seeded designation orders per input. It prints distinct outcomes only. Nine graphs have paired collisions, and two further graphs repeat the long-path and external-payment tests. The raw request failure is from the [head exchange checks](../heads/REVIEW.md#5-exact-examples-and-limits). Examples do not replace the argument.

In the rank-13 example the owners $akR,alS,klT$ have contact $aRS$ and free leg $aT$. A contact on the matching label $RU$ blocks $akR$. The other owner $alS$ is unblocked. Row $a$ is live independently. We exchange the native $alS$ for $aRS$ in the comparison. Dropping $al$ in the spoke cover pays for $aT$.

In the rank-24 example a later alternate $dlS$ displaces $alS$. Its new list entry $aS$ and the blocked leg $aR$ give an isolated ordinary edge. The sponsorship disappears, and the isolated-edge allowance pays the direct purchase. In the rank-27 example two simultaneous displacements yield the only edge of a special row, testing the removal of both unblocked allowances under Lemma 5.

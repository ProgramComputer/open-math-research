# Independent review of the strict cover bound for type 3 exceptional owners

26 December 2026 UTC · Tuza #343 · Agent-assisted mathematical review by OpenAI Codex

**Verdict.** Pass for Theorem 1 and Corollary 2 of [the combined argument](all-type-three.md). I found no outstanding obstruction to the revised [common-tip exchange](equal-geometry.md). I formed this judgment from the proof files without consulting the component review reports. This is a written review of a partial theorem. It makes no novelty or formal verification claim.

## Scope

Let $G$ be a finite simple graph with a fixed maximum packing of $k$ edge-disjoint triangles. Remove the edges of **all** exceptional owners to define $R$, including owners outside the chosen family. Choose a nonempty family of exceptional owners that each have a common neighbor of their three vertices in $R$. If $m$ counts all exceptional owners outside the family, the argument proves

$$
\tau(G)\le 2k+m-1.
$$

No minimal-counterexample assumption, lack of five-clique units, uniformity assumption on all owners or restriction on spoke repetitions is needed. With the entire type 3 family chosen, $m\le1$ suffices for Tuza's inequality. If this family is empty and there is at most one exceptional owner, the separate [unit bound](../packing-units/units.md#an-unconditional-corollary) gives the inequality. The strict conclusion at $m=0$ uses nonemptiness. A graph consisting of one four-clique illustrates why. The bound alone does not give Tuza's inequality when at least two exceptional owners lie outside type 3.

## From the definitions to the requests

I checked the uses of the [unit lemma](../packing-units/units.md), [tip lemma](../packing-units/path.md), [first exchange](../frontiers/transport/proof.md#first-exchange) and [localization](../labels/localization/localization.md). An unchosen exceptional owner is paid for in full. Every remaining triangle using one chosen owner is its face or a page on its unique tip. Every triangle using two chosen owners needs a mark on each of their two positions. With three chosen owners it needs at least two marked positions on the triangle itself. Thus an unpaid triangle containing a one-mark owner outside the face and page cases uses its unmarked edge and two core positions. Localization forces these two positions to have the same label in distinct four-cliques. Its alternative requiring two auxiliary labels on the one-mark owner is impossible. If no core owner exists, the spoke purchased for any one-mark owner can be included in a minimum cover of its own unit. This gives an actual duplicate.

At the core I checked the transfer in [direct.md](direct.md), including the role of [the collision cases](collisions.md). Positions of a nonuniform owner use the same connector, once at each of two positions. Two nonuniform owners cannot be adjacent because the exchange in [isolated.md](isolated.md) uses the three label pairs and two core triangles without inserting the connector. The partners at a uniform position have distinct slots. In the equal orientation case of [uniform.md](uniform.md#2-geometry-at-a-preferred-position), the extra triangle would be an enlarged demand with equal tips. In the reversed case a virtual connector would occur as an unmarked position of an ordinary pair. Both are forbidden. The same check for a virtual connector excludes the extra opposite-face occurrence through the third terminal. These deductions give both the bound $s-1$ and the distinct, pairwise nonadjacent partner tips needed in the exchanges.

## Common tip

Here I use the names of [equal-geometry.md](equal-geometry.md). I reconstructed the changes in both orientations of the demand at $X$. The roots are $i,j$, in variable order. All adjacency statements below refer to $R$.

The four core owners are distinct. The terminals $d,e$ can agree. Disjointness of the exterior pairs at the packed face separates the two root pairs. An owner edge to the opposite face would force an extra common neighbor there or a demand through another position at $X$. In particular the comparison owner $T$ need not be uniform. If $ey$ were residual, the demand $rye$ would have a different connector from $rbe$ at a different position of $T$, contradicting the two-position lemma even for nonuniform $T$. The contact lemmas apply to $D'$ since their first lemma uses only the two core positions in its demand.

The usual six insertions gain one triangle after the face of $U$ and four owners are removed. Each virtual owner also removed contributes one replacement page. Repacking $V,W$ uses labels $yp,xp$, respectively. Their private packed edges belong only to their own units. A unit through $t$ can affect a genuine request unit only at its root. The vertex $t$ is outside the request unit and adjacent to the root, so any other shared edge would violate private-parts separation. One root conflict alone is harmless. A disjoint remote conflict can accompany it only in a five-clique. There the other matching frees the noncentral packed pair. The sole candidate for failure is the edge to the center. This identifies one physical request independently of which permitted root conflict occurs.

### Rooted comparison source

For genuine $E$ containing $J$, the triangle $Jbt$ forces $Jb$ unused since $E$ misses $t$. For virtual $E$ with $l=J$, use $Jbh$ even when $Jb$ was packed. In both cases at most one edge besides $Jb$ consumed at $J$ by $E$ can be a direct request. The unit $N$, if needed, frees $Jb,bt$ together, uses $Jt$ and one further edge at $J$, and the separate choice is $\alpha=I$. Distinct conflicts from $E,N$ in one request unit would force three common vertices or an edge between private parts. In the virtual case a conflict at $Jh$ together with $Jq$ in $N$ would give the extra common neighbor $q$ on $bh$.

Switching a consumed unused $Jz$ to the page $dwz$ leaves only $B$ able to obstruct freeing $dz$. Its unit $H$ is separated from the root units by $D,Y$ and from $V$ by $Y$. It misses $x,p,w$. When $z=b$, overlap with $B$ would give two common neighbors on $br$. The other two candidate values of $z$ each permit at most one affected demand by the outside vertex observation. Two demands with the same $z$ cannot share $H$, because their two terminals would be adjacent, giving an equal-tip pair or an owner edge in $H$.

For a blocking edge opposite $dz$ in $H$, neither endpoint sees a root. The only neighbor of $J$ in $H$ is $z$ and the only possible neighbor of $I$ there is $v$, both outside $B$. The exclusion of $v$ uses the residual triangle $vkp$ from [the two-demand setup](two-units.md#1-setup). If an endpoint $a$ were the nontip endpoint of a protection at $J$, then $az$ forces the missing tip $z$. At $I$, the ordinary pair $Iad$ would require the opposite spoke of the one-mark position $Ia$ to be packed opposite $yp$. Either $Ia$ is unmarked, or that spoke uses a third terminal missing $p$. Both are impossible. Thus an incident pair of new unused edges cannot pay for a switch obstruction and a contact simultaneously. For a matching change, avoid the one possible contact through $r$ at $I$ or the shared edge with $A_I$ as required. This leaves at most two failures at $B$ and at most one direct loss.

### Outside comparison sources

If neither root sees $r$, the choice of $\alpha$ keeps $A_\alpha$ away from $E$. The change at $N_r$ can avoid the shared edge with $A_\alpha$, while $B$ handles the overlap with $N_r$. A matching at $B$ cannot hit a protection or root contact through $r$.

If $J$ sees $r$, set $\alpha=J$. It matters that the proof fixes $P$ before trying individual demands. In a four-clique freeing $rt$ may force $Jq$. If both $Jt,rt$ were unused there is no change at $P$. Otherwise the packed edge places the entire triangle $Jrt$ in one unit. The proposed packing frees both prescriptions and uses just $Jr,Jq$ at $J$. Any overlap of $B$ with a unit through $J$ must contain $r$, and any protection there must have tip $r$. Thus $B$ avoids the unique possible contact at $J$, including an overlap with $P$. A bare $rk$ cannot make this contact because $k$ misses $J$ and sees $x,p$. The only possible remote conflict accompanying a root conflict in a request unit at $J$ is from $E$, disjoint from $P$. The other root has no change through $t$.

If the virtual connector is at $I$, the edge $Iz$ cannot meet the change in $P$. If at $J$, there are at most two possible forced values to check.

1. For $z=r$, $E$ misses $H$. A shared edge with $B$ contains $r$ and can be avoided along with $dr$ by $H$, including a bare $rk$. When $B=H$, change this one unit to free $rk,rd$ together for this attempt. It cannot share an edge with $P$ since its only neighbor of $J$ is $r$. It is separated from the partner request by $Y$ and misses $w$.
2. For $z=q$, the edge $rz$ is present and $rd$ is absent by uniqueness on $Jd$. Thus $r$ is outside $H$ and any shared edge of $B,H$ contains $z$. The only additional charge is for an edge of $H$ used by $E$. Both $b,e$ miss $z$ by uniqueness on $br,er$. For virtual $E$ only $hl$ could be charged. For genuine $E$ use the outside vertex observation at $z$. This costs at most one demand. Neither endpoint of a charged edge sees a root, as $z,v$ are outside $E$. The preceding protection argument still applies. The extra possibility $a=d$ at $I$ is excluded because $Id$ already belongs to $Y$. A matching change at $E$ cannot incur this charge as both its new edges touch $b$ or $e$.

I checked separately the two ways the count could exceed three.

* If each source spends a double protection, use the alternate page at the first demand of the owner blocked by $B$. The contact count must include **all** units through the roots, including the reserve $K$ at $jz$. The two spent protections then exclude any other consumed base contact there or at the partner. If $jr$ is present, $r=z$ by uniqueness, and $K$ contains $t$ and can free both $jr,rt$. Otherwise any overlap of $K,N_r$ requires $t$ in $K$ and is $tz$ by $rz$. Avoid it in $K$. The changes through $t$ at $i,r$ can be consolidated when needed. The remaining spoke $d_2z$ is outside all changes through $t$ and both roots. This supplies a successful exchange.
* Two remote conflicts in one request unit force a five-clique $K$ centered at its root. The vertices $r,b$ are outside since $K$ misses $t$. Also $k$ misses the root and $e$ is outside by private-parts separation across $K,B$. Changing to $egk$ removes the $B$ contact by the outside vertex observation at $k$. For virtual $E$ the spent contact in $K$ is $hl$, with $l$ missing $k$ by the same separation. There is no second contact with $A_\alpha$. For genuine $E$, the possible avoidances at $b,e$ are assigned to separate units $E,B_e$. Each ordinary connector in $K$ can now be freed. The opposite partner requests lie in distinct units, at most one affected by each outside source. At most one partner request was in $K$ itself. This gives the bound of three.

## Remaining inputs and strictness

I checked the hypotheses and use of [the unequal-tip result](unequal-virtual.md), including its stronger bound for different initial vertices. Choosing two high-degree occurrences and a third distinguished occurrence on one face gives an oriented triangle. A directed two-edge path uses at least one of the two high-degree occurrences, with both tips and both initial vertices distinct. Either ordering is allowed in the unequal-tip theorem. Hence at most one slot permits degree three on a face with three distinguished slots. The bounds concern enlarged degrees, including virtual connectors.

I checked the use of [the two-mark random cover](donor-geometry.md) and [the mixed budget](mixed-budget.md). Nonuniform partners each have one incident position per neighbor. The donor split uses two distinct uniform neighbors. The opposite-face and shared-label exclusions concern core positions and their tips, independent of whether the connector is ordinary or virtual. In particular $av$ in the donor lemma is excluded by uniqueness on $ab$ using $bv$. No random bit of the one-mark owner beyond its role as an actual graph vertex is required. Fixed owners retain their split and rank in their neighbors' tests. The deterministic coverage rules thus apply after paying the one-mark owners.

I compared the expressions and pruning in `mixed-prices.py` with the cost proof and recorded minima in `mixed-prices.log`. I did not rerun the full table for this review. All four tested rows with a distinguished slot have positive minima. The lower-bound tests discard faces only for strict inequalities. The large-count estimate is $29/20-3/7=143/140>1$. The fixed-face surplus $2043/12800-1/7$ is positive. If the nonempty core has no enlarged demand, the unused allowance is $113/1000$ per owner. Thus the expected cost is strictly below the integer $2k+m$ in each nonempty-core case. Taking a union of purchases can only reduce the cost. This verifies the extra unit of saving.

## Supplementary local check

With Python 3.10 or later and assertions enabled, run

```sh
python3 -B combined-alias.py
```

This independent script tests identifications among $w,z,h,l$ and the initial vertices, including $d=e$. It uses necessary local conditions only. It tests the inserted triangles before changing the units, both choices of the distinguished root, the two switch cases, and separately the choices of the local packings in $P,N$. A surviving identification need not occur in a maximum packing. The script does not check simultaneous unit changes or replace the graph argument.

The run gave 46 provisional identifications and 467 triangle choices. Of these, 33 have rooted $E$, 216 have neither root seeing $r$, and 218 have the case $J$ sees $r$ with $\alpha=J$. The latter include three switched trials with $z=r$ and eleven with $z=q$. All 93 choices with repeated edges use only explicitly charged categories. Both fixed-unit tests passed for 16 original packing choices apiece.

## Reviewed files

The SHA-256 digests identify the versions read before any later editing.

| File | Digest |
| --- | --- |
| `all-type-three.md` | `5e20d50b8128b243261d2593ff73162f03ac219df99ffab7f02b84c84f7482bb` |
| `equal-geometry.md` | `55f20b0796a6271a4ed33d6507295a7232530b14fca9ef6b43a2ba976be3099a` |
| `virtual-structure.md` | `aeb0b138b4476f38d2682ff88a5eee769ebfaaa093d9faf0c2a01fdbc06f0d0e` |
| `unequal-virtual.md` | `b65c5d3d842a094a80a606d415edabd4d3bd63aba3567a517d9a22de862f2873` |
| `mixed-budget.md` | `4c18b3f71abe11c45ff045b69503e3439f03eee336d7b0c796fbbab3ee5ff8d5` |

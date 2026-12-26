# Review of releases along ordered routes

26 December 2026 UTC. Agent-assisted mathematical review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification.

**Verdict.** Lemma 1, Corollary 2 and Theorem 3 pass for distinct listed owners. The bound is strict under the stated nonemptiness condition. This is a criterion for a given maximum packing. It leaves Tuza's general conjecture open.

I read Sections 1–5 of [the argument](layers.md) at draft SHA-256 prefixes **073187438d27** and **21382d27b092** and checked the clarifications to Sections 1 and 3 at **62c39644b5f2**. I checked [the examples](examples.md) at **04070a3144a9** against [their script](examples.py) at **0f4acd45d970**. The initial argument with fourteen routes passed under the distinctness convention. I proposed the eight-route sharpening in the second draft and checked it by separate enumeration below. The sharpening was therefore collaborative. The review of the initial argument was independent and was not blind.

## 1. Obligations during simultaneous changes

I used the original packing to label every edge throughout the exchange. At a decreasing-index step the live edges consist of the initial forbidden edges and the targets of the moves already chosen, except for legs whose owners have been processed. Every retained owner in the processed part is safe because lower indices cannot target it. A processed leg can be forgotten because no later step in the procedure can use it. A previously chosen unused target persists, so another route cannot use that edge. No anchor can recur or become a target. An initially forbidden anchor stays forbidden.

If an owner must move, removing requests for its own legs removes at least one. The remaining edges can block at most one route apiece, because the route tips at this fixed base are distinct. Adding a single target restores at most the old count. This is sufficient even when many owners have identical target sets. The triangles chosen in this order give the final packing simultaneously. An intermediate choice can still require a lower-index owner to vacate a leg.

Distinctness of the owners matters. In a book of seven triangles on one edge, repeating the sole packed triangle twice with disjoint sets of three alternatives would count two savings against a packing of size one. The second draft makes the convention explicit. When every owner is listed, a triangle missing all bases consists entirely of eligible forbidden edges. Avoiding those three edges gives the claimed contradiction, and the lower bound follows from the packing itself.

## 2. Units and the number of requests

I used the [unit proof](../packing-units/units.md) for uniqueness of the unit of each packed residual edge, the intersection bound and containment of residual triangles. The [tip lemma](../packing-units/path.md) supplies the unique common residual neighbor of each pair in a type 3 owner. Two units through distinct vertices of that owner would supply two such neighbors if they shared an edge. A unit cannot contain two vertices of any exceptional owner.

Prepare the other changes before selecting routes. Every edge they need is already packed outside the list, a required leg, or initially unused. The first kind cannot occur on a route. Protect the second and the initially unused edges that the routes could use. For clean lists every unused side of a chosen ordinary page, every spoke and every edge of a repacked unit is excluded from the routes. This leaves at most the three edges of the triangle to be inserted.

For unrestricted lists, a unit changing to free one packed edge may need to avoid one additional incident unused edge. I checked all three sources of such an edge.

* With one packed and one unused edge in an incident pair, the unused member may lie in the unit of the packed member.
* With two packed members in distinct units, the units have at most one common edge, necessarily incident to their common vertex. Only one unit has to avoid that edge.
* In the mixed case an ordinary side can lie in the unit of a required spoke. The only side needing avoidance there is incident to that spoke, and the other unit is separated.

These cases require no combination of two extra avoidances at one unit. A four-clique can avoid the two edges by omitting the common vertex. For packed faces $012,034$ in a five-clique all unused edges join $\lbrace 1,2\rbrace$ to $\lbrace 3,4\rbrace$. The possibilities for a packed edge and incident unused edge reduce to $01,13$ and $12,13$. The proposed replacements use new edges $14,24$ and $14,23$, respectively. Both preserve two packed faces. Two prescribed packed edges in one unit need at most four new edges in total. This gives the charge of two per prescribed packed edge and one per directly required unused edge.

The [local check](layers-review.py) enumerates every maximum packing of each labeled clique and every forbidden singleton or incident pair containing a packed edge. It minimizes the number of initially unused edges in a replacement. The table gives the number of cases and the largest minimum in parentheses.

| Unit | Original packings | One packed | One packed and one unused | Two packed |
| --- | ---: | ---: | ---: | ---: |
| Four-clique | 4 | 12 (2) | 24 (2) | 12 (2) |
| Five-clique | 15 | 90 (2) | 240 (2) | 150 (3) |

## 3. Intersections in the insertion proof

An eligible triangle contains at most one edge of a given owner. Two would force the whole owner, impossible for a triangle using a listed leg and avoiding the listed bases. I get the following upper bounds for the unrestricted lists. Each row counts all listed legs, spokes, ordinary sides and connectors, including the cost of changed units through the preceding charge.

| Positions besides a listed leg | Requests |
| --- | ---: |
| Only residual edges or listed legs | 5, 4 or 3 for one, two or three listed legs |
| One type 3 position and a connector or listed leg | 7 or 6 |
| One leg from $D$ and a connector or listed leg | 5 or 4 |
| Two legs from $D$ | 5 |
| One leg from $D$ and a type 3 position | 7 |
| Two type 3 positions, at least one unmarked | 8 |

For a lone type 3 position the connector and the two spokes attach to different owner vertices. Thus their units are separated even if some of those residual edges were initially unused. For one ordinary page the [ordinary page lemma](multiple.md#1-local-conventions) lets us avoid the whole unit of a packed connector, and at most one tip uses an unused connector. With two bases meeting in a vertex, an ordinary tip cannot be the other base's remaining vertex because this would require an unused owner edge. Distinct tips suffice. For disjoint bases a forced common side requires all four cross edges unused. A shared apex then gives a five-clique unit. If one apex is on the other base, its own legs contradict the unused cross edges.

In the mixed case with intersection at the apex $v$, neither base vertex can be residually adjacent to $t$, since $vt$ is residual and the legs are inactive. With intersection at base vertex $b$, choosing $s\ne t$ removes coincidence with $bt$. The unit at $bt$ misses $c$ and can avoid $bs$. The unit at $ft$ misses $b,s$ by the packed edge $bf$ and unique residual common neighbor of $b,f$. No ordinary side competes with a second unit change.

For the last row the first row has already excluded a residual page on $jd$, so $t\ne v$. The units through $i$ are separated from the units at $x$ and $f$ by applying the type 3 condition to the appropriate one of the two owners. A unit containing both $xt$ and $fv$ would give $xv$ residual and hence two common neighbors on $ix$. If one of those outer spokes is unused, the unit of the other cannot take it. The cost is at most one leg, one unused spoke and three changes at cost two each. The argument needs no joint change of conflicting units for two packed outer spokes. Such a triangle is allowed to survive.

## 4. Passing to a cover

I checked the inputs from [the two-page cover](multiple.md#5-the-cover) and [the type 3 construction](all-type-three.md). In particular, the [purchase rules](donor-geometry.md#2-the-random-requests) retain all uncut positions of core owners. The omissions and cancellations apply to crossing positions. The one-mark owners retain their marks without relying on the cut. These facts are stronger than mere existence of a cover of a given size and are needed here. I used the previously reviewed mixed budget as an input and reran its checks.

Treating the list as unchosen gives the earlier expectation with $m+s$ outsiders. No other purchase can duplicate an exceptional edge of the list. Even if several legs are released together, a triangle losing its last payment must satisfy the insertion proof. It therefore has exactly one listed leg. Its other two edges are marked. A one-mark owner pays immediately, and two core owners put the leg among the $h$ eligible legs. One edge of the triangle is uncut and is then paid. Linearity gives the change $-2s+h/2$ even when several triangles involve one leg. With no chosen type 3 owners the value of $h$ is zero. If $D$ is nonempty in that case, use fixed unit covers. All-equal bits give a cost strictly above the mean, so some other assignment costs strictly less. When both families are empty the non-strict inequality suffices.

## 5. Examples and reproduction

With only two alternatives, forbidding all three designated legs leaves every triangle using one of two common targets. The packing falls to two. Any two of those requests can be met by routing just the affected owners to distinct targets. This tests three arbitrary forbidden edges. It does not establish necessity of three routes for the cover criterion.

For the two-center family, delete the two centers. The remaining edges join a leaf to its own apex, to first-level tips or to preceding apices. A triangle using just one center therefore needs a base at that center. A triangle with both centers uses their common base. The common neighbors of the centers are the last apices and the last owner's apex. These vertices are independent, so there is no four-clique. The number of triangles is the owner count plus $6w+2dw^2+2w$ routes for width $w$ and depth $d$. Only the $2w$ owners at level zero have ordinary pages. Every route joins its owner by the base and joins a preceding owner by the target except at level zero, where common targets link the owners at each center. The final owner's routes link the two parts. A move of the final owner must move one owner at each level, and four level-zero owners cannot use three common targets simultaneously. At width four and depth one there are 104 nonbase edges. The example script checks all 187,565 subsets of size at most three, including the empty set.

I rebuilt the mixed graph from its clique list, enumerated the units and residual pages, and found two marks at each participating type 3 owner. The leg $ab$ alone contributes to $h$. My separate search obtained 29 triangles, packing number 7 and cover number 10. The direct argument in the example also works. Apart from $abi$, all triangles belong to the single book or one of the six four-cliques. Eight edge-disjoint triangles would need $abi$ and one from every group. Avoiding $ai,bi$ in the two tip cliques forces use of $jt,ku$, respectively. The two units then both need $pq$, a contradiction.

I ran the following with Bash and Python 3.13.5, assertions enabled. Use Python 3.10 or later. Run the first two commands from the folder containing the earlier proofs and the last two from the folder containing the examples and this review.

~~~sh
bash multiple-check.sh
bash mixed-check.sh
python3 -B examples.py | diff -u examples.log -
python3 -B layers-review.py | diff -u layers-review.log -
~~~

The first commands printed the success messages for two ordinary pages and enlarged demands. Both comparisons gave no differences. The finite checks supplement the argument for arbitrarily many owners.

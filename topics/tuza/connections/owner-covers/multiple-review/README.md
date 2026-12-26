# Review of type 2 owners with two ordinary pages

26 December 2026 UTC. Independent agent-assisted mathematical review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I checked [the proposed extension](../multiple.md), initial SHA-256 prefix `896c9503d589`, against the [unit definitions](../../packing-units/units.md), [page lemma](../../packing-units/path.md), [type numbering](../../packing-units/interactions/expansion.md) and the [type 3 proof](../all-type-three.md), prefix `5e20d50b8128`. The review was not blind. There is no Lean or Rocq verification.

**Verdict.** The exchanges and the cost estimate pass. In fact $\tau(G)\le 2k+m-1$ whenever the chosen family is nonempty, including when it consists entirely of eligible type 2 owners. Here $k$ is the cardinality of the fixed maximum packing and $m$ counts all exceptional owners outside the family. Eligibility for a type 2 owner requires at least two distinct tips whose two page sides are unused in the original packing. The general conjecture remains open.

## 1. Original packing and simultaneous changes

All pages and all adjacency tests use $R$ obtained by deleting the edges of **every** exceptional owner. An ordinary side can occur in several units as an unused edge. The argument never assumes otherwise. I interpret the pairs and triples in the local lemmas as avoiding all purchased bases and using only chosen owners for their exceptional edges. A leg has no page by the definition of type 2. A unit cannot contain an exceptional edge.

In a changed unit, originally packed edges are internal to its old packing. Any newly used edge was therefore unused or already freed by that same change. Two changed units can conflict only on a common unused edge. Units through distinct vertices of a type 3 owner have no common edge by uniqueness of the common neighbor. Two distinct units for incident prescriptions meet at their common endpoint, so any shared edge also meets both prescriptions. One unit can avoid it together with its own prescription. A single unit containing both prescriptions can avoid both, including when one was originally unused.

In Lemma 1, two ordinary sides on the same base in a unit would meet at the same base endpoint. The edge joining their two tips must be packed because otherwise all three edges of a triangle are unused. The triangle through the other base endpoint would then have to be in that very unit, which would put the base in $R$. This proves the required restriction on overlaps.

## 2. Pairs

For a leg and a type 3 position, the three prescribed residual edges each contain a different vertex of the type 3 owner. No prescription, even an unused one, belongs to another prescription's unit. When the owners meet at $v$, the tip $t$ misses both base endpoints by the absence of pages on the legs. Choosing $s\ne a$ separates the ordinary page from the connector. Only $bs$ can meet the unit through $ab$. When the owners meet at $b$, choosing $s\ne t$ instead leaves only a possible contact of $bs$ with the unit through $bt$. A contact through $ft$ would require $fs$, impossible by uniqueness on $bf$. Both possible extra avoidances are incident to the prescribed edge.

For two legs, the only changed unit is the connector's packing unit, if present.

* At a common head choose distinct ordinary tips. Neither tip can be the private base vertex of the other owner because both bases have the common head. A connector unit misses all base vertices.
* At a head and an apex exclude $s=w$. A shared page edge would require the second tip to be $b$ or $c$, impossible since both have owner edges to $v$. Only $bs$ can meet the connector unit.
* At a common apex and unused connector $bd$, exclude $s=d,u=b$. A remaining collision requires $s=e,u=c$. If that is forced, the two lists of ordinary tips must be exactly the opposite base endpoints. The four cross edges are then unused, and these two owners form a five-clique unit, contradicting exceptionality. For packed $bd$, first choose two pages disjoint from its unit using Lemma 1. If the pages collide, switch the first tip. Its only possible contact is now $bs$, avoidable together with $bd$.

Each exchange inserts three edge-disjoint triangles in place of two while retaining the counts of the changed units.

## 3. Triples

With one leg, the two type 3 tips are distinct because the leg cannot have a common residual neighbor. The vertices $d,w$ miss $i,x$ by the owner edge $id$ and the pair exclusions. Choose $s\ne v$. Then $s$ is distinct from $i,x,f$ and misses $f$ by uniqueness on $df$. This keeps the two ordinary sides out of every unit needed to free the four spokes. Freeing $it,iv$ is independent of the changes through $x,f$ by separation. The two private spokes cannot lie in one unit because $xv$ is absent. If either were unused, the other could be freed independently. If both are packed, the only possible obstruction is a shared edge opposite both prescriptions in four-cliques. Thus both indicated type 3 positions are marked.

With two legs choose both tips different from $t$. If both bases contain $c$, neither list contains $t$, so the tips can also be distinct. If only one base contains $c$, its tip cannot belong to the other base, and no common edge is possible. If both apices are $c$, there is a shortcut. The earlier pair exclusions give $bf,ag$ absent. These already rule out $u=f,s=g$, respectively, on the bases $bg,af$. The extra switch in the initial draft is unnecessary. Thus $axt$ suffices throughout. Its two units are separated, and the only possible ordinary side in the unit through $at$ is $as$, which can be avoided with $at$. No ordinary side lies in the unit through $xt$. This covers all orientations.

## 4. One common cut and the strict saving

The [mixed budget](../mixed-budget.md) and [strictness audit](../mixed-audit.md) apply through the degree results assembled in the type 3 proof. Keep the original packing and temporarily pay all three edges of each of the $a$ chosen type 2 owners. The budget is then $2k+m+a$, with strict slack if any type 3 owner was chosen. The one-mark-only type 3 case can use a minimum unit cover containing a previously bought spoke.

Use the **same vertex bits** in the two constructions. Replacing three edges by the base and the uncut legs saves one in expectation per type 2 owner. This uses only the marginal probability $1/2$ on each leg. No independence from the other purchases is required. A formerly covered triangle losing its only payment would have to involve a released leg. An unchosen owner's edge or a base still pays. A leg has no page, and Lemma 2 rules out the remaining pairs. Lemma 4 excludes two legs with a type 3 edge. In a triple with just one leg, Lemma 3 guarantees that a one-mark participant has already paid its participating position. Otherwise all uncut positions of this triangle are bought. The same cut covers every triple of legs.

If no type 3 owner is chosen and $a>0$, fix the unit covers. The $2a$ legs have mean $a$ uncut, whereas an all-equal assignment leaves $2a$ uncut and has positive probability. Some assignment therefore leaves at most $a-1$ uncut. Equivalently, one can force a particular leg to cross and leave every other leg's marginal unchanged. This last conditioning is used only in the absence of type 3 owners. In the mixed case use the unconditioned strict expectation and integrality.

## 5. What fails with only one ordinary page

The following are obstructions to the pair exclusion and the same purchase rule. Both satisfy Tuza's inequality.

* Pack $vbc,wbd$ and add $vw,bs,cs,ds$. The other triangles are exactly $vbw,bcs,bds$. The two ordinary pages share $bs$. Both owners are exceptional with one ordinary page, and the leg pair $vbw$ is uncovered when $v,w$ agree opposite $b$. The packing and cover numbers are $2,3$.
* Pack $vbc,vaf,ftp,vtr$. Complete the cliques $ftpq,vtrs$ and add $ab,ac,at$. Now $vbc$ has the sole ordinary page $abc$, and $vaf$ has type 3 with tip $t$ and packed spokes $ft,vt$. With $a,b,c$ agreeing opposite $v,f$, the type 3 owner has only $vf$ uncut. In the type 3 construction without further demands it pays $vf,at$. Releasing the two cut legs at $vbc$ leaves $vab$ uncovered. The packing and cover numbers are $4,6$.

## 6. Exact checks

Use Python 3.10 or later with assertions enabled and the standard library. I used Python 3.13.5. From this review directory run

```sh
python3 -B interactions.py | diff -u interactions.log -
python3 -B cover.py | diff -u cover.log -
```

Expect no differences. The [interaction checker](interactions.py) assigns tips to named or fresh vertices up to renaming the fresh ones, using two ordinary tips at each type 2 owner. It rejects contradictions with residual adjacency, unused triangles, and prior pair exclusions in the triple tests. It considers every subset of local vertices in a changed unit, filling the remaining vertices with anonymous vertices, and every compatible old packing there. Removed outside constraints can admit extra layouts. The mathematical separation arguments above justify combining changes. This is a finite check of local options, not an enumeration of ambient graphs.

The [interaction log](interactions.log) records 96 layouts before discarding 24 forced five-clique units, 313 four-clique and 1,380 five-clique cases, 44 tip switches at a common apex and 80 tests involving an additional side avoidance. The [cover checker](cover.py) verifies local avoidance and opposition, all 104 role and bit patterns with one or three legs, and 512 oriented triple colorings. It reconstructs both boundary graphs, enumerates the triangles and units, rejects packings of one higher cardinality, and searches covers by increasing size. Its [log](cover.log) gives the counts above.

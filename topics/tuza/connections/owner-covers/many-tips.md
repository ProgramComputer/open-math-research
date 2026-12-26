# Choosing a page when its sides are packed

[Independently reviewed](tips-review.md) partial theorem for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). 26 December 2026 UTC. No Lean or Rocq verification. Use [the two-page notation](multiple.md#statement-and-strategy). In particular the residual graph $R$ is obtained from one fixed maximum packing of size $k$ by deleting the edges of **all** exceptional owners. Adjacency and common neighbors below refer to $R$.

A type 2 owner $v:bc$ has pages on the single base $bc$. Its tips are the common neighbors of $b,c$. A page $bcs$ needs two sides $bs,cs$. An ordinary page has both sides unused in the original packing. The [two-page proof](multiple.md) needs two ordinary pages in order to vary the tip during an exchange. Instead, we can change the packing in the units that hold the needed sides. The difficulty is to respect earlier changes, avoid their edges, and keep the two new changes compatible. Adjacent tips can interfere through the edge joining them. We count whole connected components of the graph induced by the tips to control this interference.

**Theorem 1.** Choose a nonempty family of exceptional owners of the following kinds, in any combination.

* Type 3 owners.
* Type 2 owners having at least two ordinary pages.
* Type 2 owners for which the graph induced in $R$ by the tips has at least nine connected components.

If $m$ exceptional owners remain outside the family then $\tau(G)\le 2k+m-1$. The [two refinements of the leg cut](free-gain.md) also apply. The last condition allows every page to have both sides packed in units.

Here we call a type 2 owner satisfying the third condition **flexible**. When the second condition also holds we may just use its two ordinary pages. No simultaneous assignment of tips to all chosen owners is needed.

## 1. Extending a partial exchange

Use the unit facts from [the unit lemma](../packing-units/units.md) and [the page argument](../packing-units/path.md). Every residual triangle lies in a unique unit. Two units sharing an edge share only that edge, which is unused. No edge joins their private vertex sets. In particular, given a unit $E$ and a vertex $w$ outside it, at most one unit through $w$ shares an edge with $E$. Indeed the endpoints of that edge are then the only neighbors of $w$ in $E$. We will also use this observation for an edge in place of $E$, when uniqueness follows directly from the triangle through $w$.

Suppose we have freed a set of distinct prescribed residual edges, to be used by triangles in a packing exchange. The following bookkeeping describes all the conflicts with a new page.

* For each **originally packed** prescription change only the unit packing it. Group prescriptions in the same unit and count this changed unit as one source. Its contribution to the set of occupied edges is all the edges of its new local packing, together with the originally packed prescriptions in this unit.
* Count each **originally unused** prescription as a separate source, a single edge, even when it is in a changed unit. It counts as occupied. Require the local changes to avoid all the prescriptions and not to collide with one another.

Each source thus has a vertex set, that of a clique or of a single edge. Other exceptional edges used in the exchange are outside $R$. Write $d$ for the number of sources, at most the number of prescribed residual edges.

**Lemma 2.** Let $b,c$ be the base endpoints of an additional type 2 owner. A source is rooted if it contains either endpoint. It cannot contain both. Let $r_b,r_c$ count these sources, and let $r=r_b+r_c$. If the number of components on the tips exceeds

$$
2d-r+2\binom{r_b}{2}+2\binom{r_c}{2},
\tag{1}
$$

then some page can be added at this owner, freeing its sides while leaving every earlier choice fixed. Each new change affects only a unit originally packing one of these two sides and preserves the number of triangles in that unit.

**Proof.** Choose one representative $s$ in each component. A new unit at $b$ is the original unit packing $bs$, if this edge was packed. Define the new unit at $c$ in the same way. Distinct representatives cannot give the same unit at the same endpoint, since they would be adjacent. We discard some representatives before making the two changes.

1. For each rooted source discard the component containing any tips in that source. This costs at most one because the source is a clique. This excludes any earlier direct use of either required side, including use of an originally unused side. Neither new unit has already been changed. Moreover a source through $b$ cannot share an edge with the new unit through $c$ for a surviving representative. If it did, the edge $bs$ and separation of private vertices would put $s$ in the source. The same holds with the two endpoints reversed.
2. A source through neither endpoint can share an edge with at most one new unit at each endpoint, by the outside vertex observation. Discard those representatives at a cost of at most two per such source.
3. At a new unit through $b$ every remaining conflict from a rooted source has to be at $b$, since an edge in common with a different unit through $b$ contains $b$. One such source gives at most one conflict edge in this new unit. For each pair of sources through $b$, discard representatives for which the two sources conflict at distinct edges $bq,bu$ in the new unit. There are at most two such representatives. Indeed the first source can use at most two originally unused edges at $b$. For a single edge this is automatic. In a changed four-clique the replacement has degree at most two at $b$. In a five-clique the original packing leaves at most two edges unused at $b$. Any shared edge was unused. Now fix $bq$. Two distinct new units sharing $bq$ could not both contain distinct second conflict edges from the second source. Their other endpoints would lie in the two private parts and be adjacent in that source. If those endpoints coincided, the new units would share a triangle. This proves the count. Repeat at $c$.

These charges sum to (1). At a surviving tip each new unit need only avoid its prescribed side and at most one extra edge through the corresponding endpoint. Either a four-clique or a five-clique can do this. If one or both sides were originally unused, there is no further constraint. A new unit through one base endpoint cannot touch the side at the other, since the base is absent from $R$.

Suppose both units are needed and share an edge. They already meet at $s$, so that edge is $st$ for another tip $t$ adjacent to $s$. If the new unit at $b$ has a conflict $bq$ then $q\ne s,t$ by the first discard. A four-clique cannot have this conflict because $bq$ and $st$ are disjoint and both originally unused. In a five-clique with this conflict choose the fifth vertex outside $b,s,t,q$ as center, and the matching $bt,sq$ on the four remaining vertices. This avoids $bs,bq,st$ together. If there is no conflict just avoid the incident pair $bs,st$. In all cases this unit avoids the common edge, and the other unit need only avoid its own incident obligations. The changes are compatible. $\square$

The following observation improves (1) for a concentration of sources at one endpoint. Two rooted sources sharing both $b$ and a second vertex $u$ cannot give distinct conflict edges at $b$ in Step 3. For two clique sources their distinct edges would have to go to private vertices, which cannot be adjacent. If one of the edges is $bu$ instead, the other source would share a triangle with the new unit. This last argument also treats an edge source. Two distinct edge sources cannot both consist of $bu$.

**Corollary 3.** Nine components suffice in each of the following cases.

* $d\le4$ and $r_b,r_c\le2$. Then $2\binom{r_x}{2}\le r_x$ at each endpoint $x$.
* There are at most three prescriptions, and two of them are sides of one earlier page, with its tip $u$ outside $b,c$ or both sides originally unused. The only additional case is three sources through the same endpoint, say $b$. If $u\ne b$ the observation removes at least one pair of sources. This leaves a bound of $3+4=7$. When $u=b$ and the two earlier sides were originally unused, both are single-edge sources. A pair containing such a source costs at most one in Step 3 by fixing its only edge first. This leaves a bound of $3+3=6$.

## 2. Applying the extension

We verify the three structural lemmas used in [the proof for ordinary pages](multiple.md). We retain all earlier cases with no need for flexibility, including their notation. In each additional case we seek to replace some exceptional owners by one more triangle, while changing units as in Lemma 2. All prescribed edges in $R$ are distinct by construction. All other edges being used belong to the exceptional owners we remove.

### Pair demands

As in [the ordinary pair exclusion](multiple.md#2-pairs), no pair avoiding the purchased bases can use a selected leg.

First take a leg $vb$ at a flexible owner $A=v:bc$, and a position of a type 3 owner $X$ with tip $t$.

* For $X=vaf$ prescribe $ab,vt,ft$ for the pair $vab$ and page $vft$. The three sources are separated since they run through different vertices $a,v,f$ of $X$. The sources for $vt,ft$ miss both $b,c$, since $t$ sees $v$ and neither leg has a page. Thus at most one source is rooted.
* For $X=baf$ prescribe $av,bt,ft$ for $bav,bft$. The three sources are again separated. The source through $v$ misses both $b,c$. Thus each endpoint occurs in at most two sources.

Corollary 3 adds the page of $A$ and gives three triangles for two.

For two legs let $A$ be flexible, and denote the other type 2 owner by $B$. First free the single residual connector. If we use two ordinary choices at $B$, choose one whose sides miss the unit changed at the connector, possible by [the unit observation](multiple.md#1-local-conventions). For an initially unused connector just avoid using that edge in the page. At most one tip can use a particular side on a given base. If instead we use flexibility at $B$, apply Lemma 2 with one source. At most two components are discarded. Avoid also the two base endpoints of $A$ as the tip, at a further cost of at most two components.

Now exactly three residual edges have been prescribed, the connector and the two page sides at $B$. Add the page at $A$ by Corollary 3. This again gives three for two. No distinction between head and apex intersections is needed here.

### Triples with one leg

We show that both type 3 positions must still be marked. Write the three owners as in [the marking proof](multiple.md#3-triples-with-one-leg), namely $X=ijx,Y=idf$ of tips $t,v$, and $D=j:dw$ flexible. The triangle is $ijd$. The exclusions $iw,xd,xw$ follow from the pair argument just proved. The tips $t,v$ differ since $jd$ is a leg.

If either $xt$ or $fv$ is unused, free $it,iv,xt,fv$ as in that proof. The units at $i$ can free the two incident edges. They are separated from the units at $x,f$ by the uniqueness of the common neighbor in each type 3 owner. A unit containing both $xt,fv$ would give $xv$ and contradict uniqueness on $ix$. Thus one unused edge suffices for the simultaneous change.

The sources through $i,x$ miss $d,w$ by $id$ outside $R$ and the three exclusions above. At most one other source remains. Corollary 3 supplies a page through $dw$. Together with $ijd,ixt,ifv$ this gives four for three, which is impossible. Thus both opposite spokes were packed.

### Triples with two legs

As in [the ordinary proof](multiple.md#4-triples-with-two-legs), write the demand $abc$ with $X=abx$ of tip $t$ and type 2 owners $A,B$ using $ac,bc$ with third vertices $f,g$. Take $A$ flexible, by symmetry. The pair exclusions give $cx,bf,ag$ absent exactly as in that proof.

Reserve $at,xt$ to use $axt$. The units are separated. Prepare a page of $B$ first. If two ordinary choices are available, choose a tip $u\ne t$. The ordinary proof shows this works independently of the page at $A$. Indeed the base of $B$ consists of $g$ and one of $b,c$. Neither $b$ nor $c$ lies in the unit through $x$, and it cannot contain both $g$ and $u$. Indeed when the base is $cg$ the leg $bg$ excludes $xg$ by the pair exclusion, while for base $bg$ the edge $xu$ would give a second common neighbor on $bx$. Neither base endpoint is in a unit through $a$, by $ab,ac,ag$ absent. The reserved sides themselves cannot coincide with the chosen ordinary sides.

If $B$ is also flexible and we use that condition, just apply Lemma 2 with the two sources. Each endpoint lies in at most two of them. This prepares $B$ without changing either earlier choice.

There are at most four sources. We count them at the base endpoints of $A$.

* If the endpoint is $a$, only the source of $at$ can contain it. The other sources contain $x$, the base endpoint $b$ or $c$ of $B$, or $g$, all nonneighbors of $a$.
* If the endpoint is $c$, the sources of $at,xt$ miss $c$. At most two sources remain.
* At $f$ the source through $a$ is absent by $af$ outside $R$. The source through $b$ or $c$ used at $B$ also misses $f$, by $bf$ absent and $cf$ outside $R$. This again leaves at most two.

Corollary 3 therefore adds the page at $A$. With $abc,axt$ and the page at $B$ this gives four for three, a contradiction.

## 3. Conclusion

The exchanges establish exactly the same exclusions and marking conclusions as Lemmas 2 to 4 in [the two-page proof](multiple.md). The [cover step](multiple.md#5-the-cover) uses these statements alone about the new owners. It uses the original packing and the original residual graph, so changes in mutually different packing exchanges do not have to agree. It gives Theorem 1, including the leg-cut refinements. $\square$

## 4. How many tips can remain?

**Corollary 4.** In a graph violating Tuza's inequality, every maximum packing has at least two exceptional owners of the following kinds.

* An owner with no page.
* A type 2 owner with no ordinary page and at most 16 tips.
* A type 2 owner with exactly one ordinary page. The component containing its ordinary tip is a star centered at that tip, possibly an isolated vertex. There are at most 14 other tips outside this component.

Indeed suppose at most one exceptional owner remains after making all the choices of Theorem 1. If the chosen family is nonempty then the theorem gives the bound. If there are no exceptional owners use the [unit covers](../packing-units/units.md) alone. With just one exceptional owner, buy two edges of that owner including an active base if there is one, then take the unit covers. A type 3 owner would already have qualified. No triangle uses exactly two edges of an owner without being that owner itself. Thus this also costs at most $2k$.

To see the bounds, every adjacent pair of tips $s,t$ gives two residual triangles $bst,cst$ in distinct units since $bc$ is absent in $R$. Hence every edge between tips is unused. If $bs$ is packed, all the triangles $bst$ lie in its unique unit. Two different neighbors of $s$ would then be adjacent, giving an unused triangle on these three tips. This is impossible. The same holds for $cs$. So only an ordinary tip can have degree at least two in the tip graph. After choosing every eligible owner in Theorem 1, each unchosen type 2 owner has at most eight tip components, giving the bounds. $\square$


## Example and local checks

The independent reviewer supplied this example where the packed-side extension applies. Start with $vbc$. For each of nine new vertices $s$, add one four-clique on $b,s$ and two fresh vertices, then another on $c,s$ and two more fresh vertices. Pack $vbc$ and one face in each four-clique containing the corresponding side $bs$ or $cs$. Outside these cliques the only triangles are $vbc$ and the nine triangles $bcs$. They all use $bc$, so the packing of size $19$ is maximum. Its sole exceptional owner $vbc$ has nine isolated tips. Both sides of every page are packed.

With Python 3.10 or later and assertions enabled, run the [local checker](check_tips.py) in this directory.

~~~sh
python3 -B check_tips.py
~~~

Expect 64 and 1,125 source tests on four- and five-cliques, respectively. The disjoint conflicts in Lemma 2 occur in zero and 120 ordered cases. The script also checks the numerical maxima $8,7,6$ in Corollary 3 and counts 82 triangles in the example. The exchanges in arbitrary graphs are justified on paper.

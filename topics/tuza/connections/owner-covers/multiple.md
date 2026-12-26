# Two ordinary pages alongside arbitrary type 3 owners

Partial theorem for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC. **Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for the argument, tests and [independent agent-assisted review](multiple-review/README.md). No priority claim. Use the [unit definitions](../packing-units/units.md), [page lemma](../packing-units/path.md), and the [type 3 budget](mixed-budget.md). We use the numbering of [the expansion argument](../packing-units/interactions/expansion.md).

## Statement and strategy

Fix a maximum triangle packing of size $k$. Its members are owners. A unit is a four-clique containing one owner or a five-clique containing two owners. In either case all other clique edges must be unused by the packing. Owners in no unit are exceptional. Deleting the edges of all exceptional owners leaves the residual graph $R$. All statements about adjacency below refer to $R$.

A page on an exceptional owner is a triangle on one of its edges with both other edges in $R$. A page is **ordinary** when these two other edges are unused by the packing. A type 3 owner $X$ has pages on all three edges, necessarily with a single tip $t$. Each pair of vertices of $X$ has exactly the common residual neighbor $t$. Of the three spokes from $t$ to $X$, at least one is packed in a unit, since otherwise $X$ belongs to a four-clique unit. The position of $X$ opposite such a packed spoke is called marked.

A type 2 owner has pages on just one edge, called its base. Its remaining vertex is its apex. Its other two edges are legs, directed from the apex to the base endpoints. Write $A=v:bc$ for an owner with apex $v$ and base $bc$. The endpoints of each leg have no common neighbor. For any page tip $s$ on $bc$ this implies that the hinge $vs$ is absent from $R$.

**Theorem.** Choose a nonempty family of exceptional owners. Each chosen owner must either have type 3 or have type 2 with at least two distinct ordinary pages. Let $m$ be the number of other exceptional owners. Then

$$
\tau(G)\le 2k+m-1.
$$

In particular, Tuza holds when at most one exceptional owner is ineligible. If none are eligible in this last assertion, use the [one-owner argument](../packing-units/units.md).

There is no restriction on how the hinges lie among the other owners. The second ordinary page is important. It lets us avoid interference when several owners are moved onto pages in a packing exchange. Ordinary pages may have their unused sides in units. No global assignment of pages is required.

The basic idea is to spend one on each chosen type 2 base and one in expectation on its legs. We use the same random cut as for the type 3 owners. Every triangle of three selected positions is then covered by an uncut edge except possibly when a type 3 owner with a single mark omits an unmarked position. We will exclude that possibility for triangles involving the new owners. We must also exclude new triangles with two chosen positions and a residual connector.

## 1. Local conventions

We use all triangles on edges from distinct chosen owners before any further cover choices. In the next three sections discard triangles already containing a paid base. A **pair** uses two positions from different owners and an edge of $R$ called the connector. A **triple** uses three positions from different owners. Different owners share at most one vertex.

We use the [local unit rules](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#local-facts). To free a packed edge of $R$, repack its unit at unchanged cardinality. A unit can avoid any two incident edges and a five-clique can avoid any two edges. Thus two incident edges in $R$ can be freed together. When packed in two units, let one of these also avoid any shared edge, which is incident to the common vertex. Units containing different vertices of one type 3 owner share no edge, since otherwise its two vertices would have two common neighbors.

The following observation protects ordinary pages from these changes.

**Lemma 1.** In any fixed unit $K$, at most one ordinary page on $bc$ has a side in $K$.

**Proof.** The unit cannot contain both $b,c$. Say it contains $b$ and both $bs,bs'$ for distinct ordinary tips. Then $ss'$ belongs to $K$ and must be packed, since $bs,bs'$ are unused. But $css'$ is a triangle of $R$, so it lies in a unit. The packed edge $ss'$ belongs only to $K$, forcing $c$ into $K$. This is impossible. $\square$

## 2. Pairs

**Lemma 2.** No pair avoiding the purchased bases uses a leg of a chosen type 2 owner.

**Proof for one leg and a type 3 edge.** Take $A=v:bc$ and a type 3 owner $X$ with tip $t$. The proposed pair uses $vb$. The owners meet in $v$ or $b$.

* If $X=vaf$, the pair is $vab$ with connector $ab$. Choose an ordinary tip $s\ne a$ for $A$. Replace $A,X$ by $vab,bcs,vft$. To free $ab,vt,ft$ use separated units through $a,v,f$ respectively. A unit for $vt$ or $ft$ contains neither $b$ nor $c$ because neither is adjacent to $t$, by inactivity of the legs $vb,vc$. The unit packing $ab$, if present, misses $c$ and can also avoid $bs$ since this edge meets $ab$. The three new triangles have disjoint edges.
* If $X=baf$, the pair is $bav$ with connector $av$. Choose an ordinary tip $s\ne t$. Use $bav,bcs,bft$. Free $av,bt,ft$ as above. A unit for $av$ misses $b,c$ by $vb,vc$. A unit for $bt$ misses $c$ and can also avoid $bs$. A unit for $ft$ misses $s$, since $s\ne f$ by $bf$ an owner edge and $fs$ would make $s$ another common neighbor on $bf$.

Each case increases the packing, a contradiction.

**Proof for two legs.** In each case replace the two owners by the pair triangle and a chosen ordinary page of each. Write $K$ for the unit packing the connector if one exists. Only this unit needs changing.

* At a common head write the owners $v:bc,w:bd$ with connector $vw$. Choose distinct tips $s,u$. Neither tip can be either apex since its edge to $b$ is residual. The pages $bcs,bdu$ can share no edge. Indeed a tip of one cannot be the other private base vertex, since that vertex has a packed edge to $b$. The unit $K$ misses all of $b,c,d$ since each has an owner edge to $v$ or $w$.
* At an apex and a head use $v:bc,w:vd$ with connector $bw$. Choose tips $s,u$ respectively, avoiding $s=w$. The pages $bcs,vdu$ miss the connector. They cannot share an edge because their bases are disjoint and $u$ can be neither $b$ nor $c$ by $vb,vc$ owner edges. This also covers equal tips. The unit $K$ misses $v,c,d$ by $vw,bc,wd$. Thus it can meet the page edges only in $bs$, which it can avoid together with $bw$.
* At a common apex write $v:bc,v:de$ with connector $bd$. Use tips $s,u$, avoiding $s=d$ and $u=b$. Since the bases are disjoint, the only possible shared edge of the pages $bcs,deu$ now occurs when $s=e$ and $u=c$. If $bd$ is unused, both exclusions $s\ne d,u\ne b$ can be met and the shared edge avoided. Indeed the only obstruction would give ordinary tip lists exactly $\lbrace d,e\rbrace$ and $\lbrace b,c\rbrace$. In that case all four cross edges between $bc$ and $de$ are unused, giving a five-clique unit contrary to exceptionality. If $bd$ is packed, the exclusions hold automatically. By Lemma 1, choose a tip on each side whose page has no edge in $K$. If this creates the shared edge, change the first tip. Now $K$ could meet the first page only at $bs$ since $c$ misses $b$. It can avoid both $bd$ and $bs$.

All possibilities augment the packing. This proves Lemma 2. $\square$

## 3. Triples with one leg

**Lemma 3.** If the three positions of a triple consist of one leg and two type 3 positions, both type 3 positions are marked.

**Proof.** Write the triangle as $ijd$, with type 3 owners $X=ijx,Y=idf$ of tips $t,v$, and type 2 owner $D=j:dw$ whose leg $jd$ points from $j$ to $d$. The six owner vertices are distinct since any coincidence beyond the three specified intersections repeats an owner edge. We have $t\ne v$, or $jd$ would have a common neighbor.

Choose an ordinary tip $s\ne v$ at $D$. Attempt to replace the three owners by

$$
ijd,\qquad ixt,\qquad ifv,\qquad dws .
$$

The units through $i$ can free $it,iv$ together. They are separated from units through $x,f$. The issue is freeing $xt,fv$ simultaneously.

First we check why the two unused edges $ds,ws$ impose no restriction. Both $d,w$ miss $i$ and $x$. Indeed $id$ is an owner edge, and $iw,xd,xw$ would give pairs using the legs $jw,jd,jw$ and positions $ij,jx,jx$ respectively, forbidden by Lemma 2. Also $f$ misses $s$, since $s\ne f$ by $df$ and adjacency would give another common neighbor on $df$. Thus neither unused edge lies in any unit through $i,x,f$, or coincides with any required spoke. Here $s\ne i,x$ also follows from adjacency to $d$.

Neither $t$ nor $v$ belongs to either type 3 owner since it is adjacent to $i$. No unit contains both $xt$ and $fv$, since $xv$ would give a second common neighbor on $ix$. Consequently if either spoke were unused, both could be freed, by changing at most one unit. This would augment. Thus both spokes are packed, as required. $\square$

The same argument also recovers the common opposite label of the [first pair exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange). If the two units did not meet in an edge, each could free its spoke. If either could free its spoke while avoiding their shared edge, the changes would again succeed. Thus both units must be four-cliques and the shared edge must be opposite both spokes.

## 4. Triples with two legs

**Lemma 4.** There is no triple with two legs and one type 3 position.

**Proof.** Write it as $abc$. Its type 3 owner is $X=abx$ with tip $t$. The type 2 owners $A,B$ use legs $ac,bc$ and have third vertices $f,g$ respectively. All six owner vertices are distinct by the same intersection argument. No owner contains $t$, since $t$ is adjacent to $a,b$.

We seek four new triangles consisting of $abc$, the two ordinary pages of $A,B$ to be chosen below, and one of $axt,bxt$. The last page needs two spokes freed in units separated at $X$.

Here are some facts about $A$, with the corresponding facts at $B$ obtained by interchanging $a,b$ and $f,g$.

* The vertex $c$ misses $x$ by Lemma 2 applied to $ac,ax$, and misses $t$ since $ac$ has no page.
* The vertex $f$ misses $b$. For apex $a$, use Lemma 2 on $af,ab$. For apex $c$, use it on $cf,cb$.
* If $A$ has apex $a$, its base is $cf$. Neither $c$ nor $f$ is in a unit through $a,b,x$. For $f$ use the owner edge $af$, the preceding fact, and Lemma 2 on $af,ax$. Its ordinary page thus causes no conflict at any such unit. Its tip cannot be $t$ because $ct$ is absent.
* If $A$ has apex $c$, its base is $af$. An ordinary tip $s$ is neither $b$ nor $x$ since $ab,ax$ belong to $X$. A unit through $b$ meets neither side of $afs$ since it misses $a,f$. A unit through $a$ misses $f$ and can avoid $as$ together with $at$ provided $s\ne t$. Finally a unit through $x$ misses $a$ and can contain $s$ only for $s=t$, by uniqueness on $ax$. We choose $s$ different from $t$.

Choose ordinary tips $s,u$ for $A,B$ respectively, initially both different from $t$. Then we can use $axt$ if the two chosen pages have no common edge. It remains to arrange this last condition.

If both owners have $c$ on their bases, neither tip can equal $t$, so we may choose the two tips distinct. The two pages cannot share an edge, as in the common-head case of Lemma 2. If just one has $c$ on its base, the bases are disjoint and its tip cannot be either base endpoint of the other owner because that endpoint has an owner edge to $c$. Even equal tips then give no common edge.

When both have apex $c$ they have bases $af,bg$. Here $s\ne b$ and $u\ne a$ since $ab$ is an owner edge. The earlier exclusions $ag,bf$ from $R$ give $s\ne g$ and $u\ne f$ as well. Thus the pages cannot share an edge. In every case the four replacements, using $axt$, are disjoint and increase the packing. $\square$

## 5. The cover

Write $a$ for the number of chosen type 2 owners. Apply the type 3 construction to the original packing, treating the $a$ new owners temporarily among the $m+a$ outsiders. By [the type 3 proof](all-type-three.md) with [the mixed estimate](mixed-budget.md) and [its strictness audit](mixed-audit.md), the expected cost is at most $2k+m+a$, strictly less if at least one type 3 owner was chosen. When there are only one-mark type 3 owners, use a minimum unit cover containing one requested spoke and count the resulting duplicate once. When none are chosen, simply cover the units and buy all exceptional positions.

Replace the three purchases on each of the $a$ owners by its base and its uncut legs. Use exactly the independent fair vertex bits of the type 3 construction, sampling bits on all vertices even when some were not needed before. Each leg costs $1/2$ in expectation. The change therefore saves $a$ in expectation.

All triangles still have a purchased edge. We need only check triangles using a newly released leg. The base handles the owner, and a leg has no page. Any remaining pair is impossible by Lemma 2. For a triple using two such legs and a type 3 position, apply Lemma 4. With one such leg and two type 3 positions, both latter positions are marked by Lemma 3. If either belongs to a one-mark owner, that position is already bought. Every other chosen type 3 owner buys all its uncut positions. Thus in this case, and also in a triple of three legs, the uncut edge guaranteed by the cut is bought.

When there are no type 3 owners in the chosen family, $a>0$. Keep the unit covers fixed. The number of uncut legs has mean $a$, but takes the value $2a$ with positive probability when all bits agree. Some assignment therefore leaves at most $a-1$ uncut legs. In the other case, the strictly smaller expectation in the type 3 proof suffices. In both cases some outcome costs at most $2k+m-1$, by integrality. $\square$

## Scope and checks

The second ordinary page cannot simply be dropped in the pair exclusion. The [review examples](multiple-review/README.md#5-what-fails-with-only-one-ordinary-page) exhibit a surviving pair both between two type 2 owners and between a type 2 and a type 3 owner. Both graphs satisfy Tuza. An owner with at most one ordinary page on a single active base, or with no page at all, may still require three purchases in this argument. The [leg cut refinement](free-gain.md) can absorb several such costs using additional savings.

Use Bash and Python 3.10 or later, with assertions enabled. From this folder run

```sh
bash multiple-check.sh
```

Expect `PASS two ordinary pages`. The [review](multiple-review/README.md) reports the interaction checks and the reconstruction of both examples. The [type 3 proof](all-type-three.md#checks-and-scope) has its own checks. The general conjecture remains open.

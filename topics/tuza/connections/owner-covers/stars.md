# Independent tips, including leaves of one star

[Independently reviewed](stars-review.md) partial extension for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). Use the fixed maximum packing, units, residual graph $R$, pages and sources of [the component proof](many-tips.md). Adjacency refers to $R$. No priority or formal verification claim.

**Theorem.** Choose any nonempty family of exceptional owners, each of type 3 or of type 2 having at least two ordinary pages or at least nine pairwise nonadjacent tips. Then

$$
\tau(G)\le 2k+m-1
$$

where $k$ is the maximum packing size and $m$ the number of unchosen exceptional owners. In particular every maximum packing of a graph violating Tuza has at least two exceptional owners that either have no page or have a single active base with at most **sixteen** tips and at most one ordinary page.

The difference from counting components is a possibly unbounded star. Its leaves provide independent choices although the two units at each leaf compete for the edge to the center. If both ordinary sides at the center are used up, **all** the leaves can be lost at once. We avoid this by choosing the order of two exchanges and sometimes changing the connector or the page at a type 3 owner.

## 1. Extension with a protected choice

Use the ordinary two-page argument for any owner with two ordinary pages. Among the others, by [the proof of Corollary 4](many-tips.md#4-how-many-tips-can-remain), every component on the tips is a singleton or an edge, except possibly one star with at least two leaves centered at the only ordinary tip. Call an owner using such a star in the nine-tip condition a **star owner**. In all other cases of the nine-tip condition we can use the component proof. Choose a representative of each component other than the star and **all leaves** of the star. This gives a maximum independent set.

**Lemma 1.** Under the hypotheses of [Lemma 2 and Corollary 3](many-tips.md#1-extending-a-partial-exchange), one may count the chosen representatives instead of components, provided earlier sources do not occupy both edges $bz,cz$ at the center $z$ of a star on the base $bc$. Use the same numerical charges. In particular nine representatives still suffice under Corollary 3.

**Proof.** At each endpoint different representatives give different units as before. In Step 1 discard a representative from a singleton or edge component if the source contains any tip from that component. For the star discard only a leaf belonging to the source, ignoring the center. Each rooted source costs at most one in total, since it is a clique. This still excludes all direct conflicts, previous changes to the new units and shared edges across opposite roots. Steps 2 and 3 use only distinctness of the units and apply verbatim.

At a surviving star leaf $s$ the two sides $bs,cs$ are packed, since $bz,cz,sz$ are unused and an unused triangle is impossible. The units packing the sides contain the triangles $bsz,csz$ respectively, so they share $sz$. By hypothesis one endpoint, say $b$, has $bz$ unoccupied. Thus its possible conflict $bq$ satisfies $q\ne z,s$. Use exactly the four- or five-clique argument in Lemma 2 to avoid $bs,sz$ and this conflict. At $c$ we need only avoid $cs$ and a possible conflict at $c$, which may now be $cz$. This proves the lemma. $\square$

## 2. Pair exclusions

**One leg.** Let the star owner be $A=v:bc$ with center $z$. We follow [the pair argument](many-tips.md#pair-demands) with a type 3 owner $X$ of tip $t$.

* For $X=vaf$ only one source is rooted, so use Lemma 1.
* For $X=baf$ and $t\ne z$, use $bav,bft$ as before. The source for $av$ misses $b,c$. The unit at $bt$, if needed, can avoid $bz$ as well as $bt$ since the two meet at $b$. The source for $ft$ misses $b$. This leaves $bz$ unoccupied.
* For $X=baf$ and $t=z$ instead use $bav,aft$. Free $av,at$ at $a$ and $ft$ at $f$. The first two can be freed together by [the incident-edge rule](multiple.md#1-local-conventions). They are separated from the third because the only common neighbor of $a,f$ is $t$. Indeed if a unit at $a$ shares an edge with one containing $ft$, it must contain $t$ by the edge $at$ and separation of private parts. A second shared vertex would violate uniqueness. The sources at $a$ miss $b$ by $ab$ and miss $c$ because $av$ is present and $vc$ is an inactive leg. Only one source can be rooted.

These exchanges have at most three sources and at most two at either endpoint. Lemma 1 adds the page of $A$.

**Two legs.** If one owner has nine components, use it last as in the component proof. A preceding star owner can choose a leaf or another representative by Lemma 1 with a single source, avoiding both later base vertices at a cost of at most two further representatives. If neither is a star owner there is nothing new to prove. Otherwise use a star owner $A$ last. Call the other owner $B$. It has two ordinary pages or is itself a star owner. Use just one ordinary page of $B$ to start, except in the last case below. If the connector is packed, write $K$ for its unit. If unused, regard just that edge as $K$.

The [ordinary pair proof](multiple.md#2-pairs) gives the three intersection patterns. We check the extra premise and compatibility of the initial page with $K$.

* At a common head $v:bc,w:bd$, the connector $vw$ misses both bases in the sense that $K$ contains none of $b,c,d$. Any ordinary page is disjoint from $K$. A single page cannot use both center edges of $A$ because its two sides meet at its tip and it has a different base.
* At an apex and a head $v:bc,w:vd$ the connector is $bw$. The source $K$ misses $v,c,d$. When $A=v:bc$, an ordinary page of $B=w:vd$ misses $K$ and cannot use a side at $c$, since $c$ misses $v$ and is different from $v,d$. When $A=w:vd$, $K$ misses both endpoints of $A$, so again the two center edges cannot both be used. For $B=v:bc$ its tip must differ from $w$. Then if necessary $K$ can avoid the side at $b$ together with $bw$. With two ordinary tips choose one different from $w$. If $B$ is a star owner instead, process $w:vd$ first and use the preceding order.
* At a common apex $A=v:bc,B=v:de$ let the connector be $bd$. If $B$ has an ordinary tip $u$ outside $b,c$, choose it. With two ordinary tips there is always such a choice, since tips $b,c$ together would give the five-clique unit with owners $A,B$. The source $K$ misses $c,e$ and can avoid $du$ together with $bd$. Neither $K$ nor this page can use an edge at $c$. If both owners are star owners, we can also reverse their roles to use an ordinary tip outside the opposite base.

In all of these cases the three prescriptions satisfy Corollary 3 because both sides of the earlier page were originally unused. Lemma 1 now gives the required augmentation.

**Two stars pointing to the opposite bases.** The only remaining case has common apex and both ordinary tips on the opposite bases. Relabel within the bases so that $d$ is the ordinary tip of $A$, and $b$ that of $B$. Use the connector $bd$ regardless of which leg pair we started with. It is unused since it belongs to both ordinary pages. We still obtain a pair triangle $vbd$.

Choose any star leaf $u$ of $B$ at its center $b$. The only earlier source $bd$ does not exclude this leaf. The two units for $du,eu$ both contain $b$, the first avoids $du,db$ and the second can avoid $eu,ub$. They share only $ub$. Neither contains $c$, since $bc$ is absent. Thus the previous sources do not occupy $cd$. Also $u$ differs from $b,c$ since it is adjacent to $b$. Apply Corollary 3 and Lemma 1 at $A$. We have three triangles for two, a contradiction. This proves all pair exclusions.

## 3. Triples

For a [triple with one leg](many-tips.md#triples-with-one-leg), at most one source is rooted at the leg owner's base, as proved there. Hence the same marking conclusion follows using Lemma 1.

For a [triple with two legs](many-tips.md#triples-with-two-legs) write $X=abx$ with tip $t$, and take the type 2 owners $A,B$ using $ac,bc$ with third vertices $f,g$ respectively. Use $abc,axt$ and one page on each base. The earlier proof gives $cx,bf,ag$ absent and $c$ not adjacent to $t$. We may assume one of the owners is a star owner. Process the owners in the following order.

* If one has nine components, take it as $A$ and the star owner as $B$.
* Otherwise take a star owner as $A$. The other owner $B$ has an ordinary tip.

Take an ordinary page of $B$ with tip $u$. Its sides miss the source of $at$ by absence of $ab,ac,ag$. For $u\ne t$ they miss the source of $xt$ by the ordinary argument in the component proof. For $u=t$, the base must be $bg$ since $ct$ is absent. Then the only side to worry about is $gt$, which a unit at $xt$ can avoid together with $xt$.

If $A$ uses nine components this suffices. Otherwise let $z$ be its ordinary center. For base $cf$, both $c,f$ miss all sources at $a,x$, including $xf$ absent by the pair exclusion for $af,ax$. A single page of $B$ cannot use both center edges. For base $af$ with $z\ne t$, the unit at $at$ can avoid $az$ together with $at$. Neither the source at $xt$ nor the page at $B$ uses $az$ since $a$ is not adjacent to $x,b,c,g$.

Finally let the base be $af$ with $z=t$. We must leave $ft$ free. It cannot be a side of the page of $B$, since neither $f$ nor $t$ belongs to that base. No source at $a$ can touch $f$. A unit at $xt$ can avoid $ft$ together with $xt$. If asked also to avoid $gt$ (when $u=t$), it cannot contain both $f,g$, since $A,B$ then both have apex $c$ and $fg$ would supply a forbidden pair using $cf,cg$. So at most one additional avoidance is needed in this unit. The sources at $at,xt$ remain separated throughout.

The four-source count at $A$ in the component proof still applies, even for $u=t$, since the sources of the ordinary page are the two edges themselves. Corollary 3 and Lemma 1 now complete the impossible four-for-three exchange.

## 4. Cover

These are the pair and triple conclusions used in [the two-page cover argument](multiple.md#5-the-cover), which gives the asserted saving. Choose all eligible owners. As in [Corollary 4](many-tips.md#4-how-many-tips-can-remain), a violation needs at least two others. Each remaining type 2 owner has an independent set of at least half its tips, by the component description at the start. It therefore has at most sixteen tips. $\square$

## Example and local checks

Start with $vbc$ and a vertex $z$. Take nine distinct vertices $s$ and, for each, put in a four-clique on $b,s,z$ and a fresh vertex, then another on $c,s,z$ and a different fresh vertex. Pack $vbc$ together with the face opposite $z$ in each clique. This packs 19 triangles. Every triangle outside the eighteen cliques uses $bc$, so 19 is maximum. The only exceptional owner is $vbc$. It has ten tips in one component, with the nine leaves independent, and just one ordinary page $bcz$.

Run the [local check](check_stars.py) with Python 3.10 or later and assertions enabled in this directory.

~~~sh
python3 -B check_stars.py
~~~

For each ordered pair of clique sizes the output gives the sizes, number of tests and number of blocked choices. Of 64 tests, exactly nine are blocked. These are precisely the cases with both center edges occupied. The proof above shows how to avoid that situation. The finite test checks the local packing options only.

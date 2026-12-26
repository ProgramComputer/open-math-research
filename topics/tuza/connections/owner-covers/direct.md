# Freeing connectors inside the exchange

Partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). 25 December 2026. The [collaborative check](direct-review.md) records contributions to the repeated-spoke cases. A [fresh independent review](direct-audit.md) passed for the full exchange and the conditional cover. No formal verification.

Use the [packing setup](README.md). Let $r$ chosen exceptional owners have type 3, and let $m$ count the other exceptional owners in a fixed maximum packing of size $k$.

**Theorem.** Every system of chosen owners has the following structure. Buy the marked position at each one-mark owner and use its other two positions as additional connectors between core owners, as defined below. At each core owner either every incident enlarged demand uses the same position, or all such demands have the same connector and use just two positions. No enlarged demand joins two owners of the second kind. No distinctness condition on spokes is required for this structure.

**Cover consequence.** Retain two marked positions per core owner, including every one used in an enlarged demand. Such a choice always exists. Call the unique position used in any enlarged demand at a participating owner of the first kind its preferred position. Suppose that on every packed face receiving a preferred position, all the retained spokes on that face are distinct. Then $\tau(G)\le 2k+m$. In particular Tuza holds if every exceptional owner has type 3 and this local distinctness condition holds. No restriction is needed on the one-mark owners’ spokes.

There is no lower bound of two on the number of packed spokes at a chosen owner. The unused spokes can lie in units. [The temporary exchange](flip.md) required the unused spokes at a one-mark owner to lie outside all units, even if they did not occur in any other chosen owner. Here we use the original packing throughout. The new point is that we need only protect the few unused edges required by a given local exchange.

## 1. The additional demands

Refer to [the local facts and pair exchanges](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md) and [localization of three-owner demands](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md). Adjacency, unless specified otherwise, means adjacency in $R$. Every chosen owner has a packed spoke. Call those with two or three marks core owners. At each remaining chosen owner buy its unique marked position and its opposite spoke, as in [the one-mark argument](flip.md). An unbought position of such an owner is called a **virtual connector**. The edges of $R$ are ordinary connectors.

An enlarged demand is a triangle using a position from each of two different core owners and one connector of either kind. Every such demand has the first-exchange property. The two core positions have their opposite spokes packed in distinct four-clique units, opposite the same shared edge. For an ordinary connector this is the first exchange. For a virtual connector it is localization, since the one-mark owner provides neither a marked position on the triangle nor two auxiliary marks off it. In either case the tips of the participating owners are distinct.

## 2. Two different positions

**Lemma.** Two enlarged demands through different positions of one core owner must have the same connector.

Suppose the contrary. Write the core owner as $X=zab$ with tip $t$ and the demands as $zac,zbe$. Use the following notation.

| Demand | Second core owner | Tip | Connector | Owner if virtual | Tip if virtual |
| --- | --- | --- | --- | --- | --- |
| $zac$ | $Y=hcd$ | $s$ | $gc$ | $D=gcw$ | $v$ |
| $zbe$ | $Z=jef$ | $u$ | $ie$ | $E=iey$ | $v'$ |

Here $\lbrace h,g\rbrace=\lbrace z,a\rbrace$ and $\lbrace j,i\rbrace=\lbrace z,b\rbrace$. The second owners and the one-mark owners in a row each intersect $X$ at exactly their indicated vertex, since owners share no edges. Their tips are outside $X$, as they are adjacent to that vertex. No such tip can be $t$, by Section 1.

The labels from Section 1 give four units, in the layout of the second pair exchange.

$$
B=\lbrace b,t,p,q\rbrace,\quad L=\lbrace d,s,p,q\rbrace,\quad
A=\lbrace a,t,l,n\rbrace,\quad M=\lbrace f,u,l,n\rbrace.
$$

Their respective packed spokes are $bt,ds,at,fu$. In particular the labels $pq,ln$ are distinct because $A,B$ meet only at $t$. The two core edges $hc,je$ cannot coincide, as then their common opposite spoke would have two labels. The demands are therefore edge-disjoint.

### Protecting the unused spokes

To free a virtual connector $gc$ we normally replace $D$ by $gwv$. This adds two edges of $R$. The edge $gv$ attaches to $X$ at $g$, just as an ordinary connector $gc$ would. The other, $wv$, is unused because $gc$ is unmarked. The same convention for $E$ uses $iyv'$ with unused $yv'$. We first check how these unused edges constrain the repacking.

* No unit through $X$ contains $wv$. Units through $g$ cannot contain $w$, and $v$ is adjacent to neither other vertex of $X$, by uniqueness of the tip on $X$.
* The edge $wv$ is outside $L$. Indeed $w$ differs from $s$ and is not adjacent to $s$. Otherwise $s$ would be the tip on $cw$ in $D$, since $cs$ lies in $R$. Distinctness here also follows from the tip of $Y$ being outside $D$ at the shared vertex $c$.
* If $wv$ lies in $M$ it is not the edge $ln$. In fact $w$ is not adjacent to $t$ by uniqueness on $gw$ in $D$. Neither is $w=t$, since $gt$ belongs to $R$. So $wv$ meets the packed edge $fu$ and can be avoided together with $fu$ by omitting their common vertex from the new packed triangle in $M$.

These arguments apply with the two rows interchanged. Thus each of $L,M$ has at most one such restriction and it is compatible with freeing its packed spoke.

**Two protected edges never coincide for distinct one-mark owners.** If $w=y$ and $v=v'$, then $g=i$ would give two owners sharing $gw$, and $g\ne i$ would give $g,i$ the common neighbor $v\ne t$. If $w=v'$ and $y=v$, then $g=i$ would put $gw$ both in $D$ and in $R$. For $g\ne i$ the triangles $giw,giy$ are ordinary pair demands. Indeed $iw,gy$ are residual spokes and $gi$ belongs to $X$. The two opposite spokes $cy,ew$ are distinct, since $c\ne w$ and $y\ne w$. By the first exchange they are packed in distinct four-cliques opposite the single label of $gi$. The private vertices $y,w$ are adjacent in $R$ by the supposed repetition. This contradicts the private-parts rule.

### When an owner occurs twice

If $Y=Z$ we have $h=j=z$, so $g=a,i=b$. If both $D,E$ exist they differ, since each meets $X$ just once. Replace $X,Y$ by $zac,zbe,abt$ and make the normal replacement at each virtual connector. This removes two core owners and adds three triangles in their place. The edge $ab$ was not used in either demand. We must free $at,bt$ and one edge at each of $a,b$, namely the corresponding ordinary connector or the replacement edge $av$ or $bv'$. The two edges at each vertex are distinct. In particular $c,e\ne t$ since $zc,ze$ are packed core edges. They can be freed by the incident-pair rule and separation at $X$. The protected unused edges do not touch these changes. This is an augmentation.

Henceforth $Y\ne Z$. The shared-label geometry in the second pair exchange depends only on $X,A,B,L,M$ and the displayed spokes. We recall the details. Neither $p$ nor $q$ is adjacent to $z$ or $a$, by uniqueness at $X$, and similarly $l,n$ are not adjacent to $z,b$. The private parts of $B,L$ have no edges between them. Thus $d,s$ are outside $A$ because $t\in A$, and the two labels avoid one another. In particular $A,L$ are disjoint and so are $B,M$. Consequently $L,M$ are distinct with no common edge, since any common edge would have to be $ds$, which is packed. No unit through either $a$ or $z$ can share an edge with $L$ since such a unit misses $p,q$. Only $B$ through $b$ can share an edge with $L$, by the private-parts rule. Exchange the two rows for $M$.

We shall pack

$$
zac,\quad zbe,\quad hds,\quad jfu .
$$

These use different edges of $X,Y,Z$. Free $ds,fu$ in $L,M$ using $pq,ln$ respectively. At $a,b$ a required edge other than $at,bt$, if packed in $A,B$ respectively, can be freed there while avoiding $ln,pq$ respectively, since it meets that edge. Otherwise leave $A,B$ unchanged. At $z$ use the incident-pair rule. All three groups of changes are separated at $X$.

If both virtual connectors belong to the same owner then $D=E=zce$, with $g=i=z$. Its two unmarked positions are $zc,ze$. Use $cev$ as its replacement. The required edges $cv,ev$ are unused. They are both protected by the preceding unused-edge argument. Indeed $v$ is adjacent neither to $a$ nor to $b$, and neither $c$ nor $e$ is adjacent to $z$. The duties at $a,b$ are $as,bu$, with none at $z$. This gives a packing improvement.

### Distinct owners in each column

Make the normal replacements at virtual connectors. The remaining four edges of $R$ needed in addition to $ds,fu$ and the protected edges are $hs,ju$ and two further edges. Use $gc$ for an ordinary first connector or $gv$ for a virtual one. In the second row use $ie$ or $iv'$ respectively.

Each of these four edges joins one vertex of $X$ to an outside vertex different from $t$. For an ordinary connector, use that $hc,je$ are owner edges and $ht,jt$ are in $R$. The four edges attach once each to $a,b$ and twice to $z$. Thus the preceding changes work unless an edge at $z$ repeats. The ordinary connectors were assumed distinct. If the repeated edge is a spoke for both demands, the [collision argument](collisions.md) gives an augmentation by rerouting one or two pages. This leaves the case of an ordinary connector equal to a spoke.

If $h=i=z$ and $s=e$ for an ordinary second connector, then $bs$ is the core edge $je$. It has two common neighbors $p,q$ in $R$, contrary to uniqueness. The reversed case is identical. This leaves only $g=i=z$ with $gc$ virtual and $ie=zv$ ordinary, up to exchanging the rows.

### An ordinary connector required as a replacement edge

Here $Y=acd$, $Z=bvf$, $D=zcw$. Replace $X,Y,Z,D$ by

$$
zac,\quad zbv,\quad cwv,\quad ads,\quad bfu .
$$

This time we need $zv,wv,cv,as,bu,ds,fu$ in $R$. The edge $wv$ is still protected. The edges $zv,cv$ are distinct and exactly one is packed. Any units containing the respective edges are separated by $D$. A unit containing $cv$ is separated from units through $a,d$ by $Y$, and from units through $b,f$ by $Z$. So it cannot interfere with freeing any other packed edge. The unused $wv$ is not in it because $cw$ is an owner edge. The remaining changes proceed as before. This again increases the packing, completing the proof of the lemma.

## 3. Transfer to the cut

The lemma implies that a core owner participating at two positions has a single connector in all of its enlarged demands. The connector has exactly one endpoint in that owner, since its two endpoints cannot form a core edge. Each incident demand uses one of the two positions at this endpoint. Each such position occurs once since two edges determine a triangle. Thus at most two positions must be retained per owner. Section 1 marks both. Complete the retention to two marked positions at every core owner.

The [exclusion of adjacent nonuniform owners](isolated.md#1-nonuniform-owners-form-an-independent-set) applies directly. Its contradiction uses the shared labels supplied by the three enlarged demands, and localization at two triangles made entirely of core edges. The five replacements in that argument do not use the connector. They require neither its availability nor a change at a one-mark owner.

In [the opposite-face argument](isolated.md#2-independence-at-the-opposite-face) the connector $ad$ may now be virtual. When $y=x$ the further triangle $axd$ is still an enlarged demand. When $y=t$ and $ad$ is virtual, the triangle $adt$ would be an ordinary pair demand using an unmarked position $ad$ of a one-mark owner. This is impossible by the first exchange. The other cases are unchanged. The [omission calculation](blocks.md) needs only that connectors are disjoint from the core edge set, that nonuniform positions occur once, and the common labels. Its hypotheses therefore hold.

To use [the repeated-request theorem](donors.md), we need two further checks.

1. In [its Section 2](donors.md#2-joint-selection-at-a-pair), fact 3, let $bd$ be virtual. If $bv$ were an edge of a requesting core owner then $bdv$ would be an ordinary pair demand at the unmarked position $bd$, impossible. If $bz$ were such an edge with tip $v$ then $bdz$ would have three owners with two equal tips, contrary to localization. The other cases use only the ordinary spoke and unit geometry.
2. In [Section 4](donors.md#4-when-can-two-nonuniform-positions-use-one-donor-slot), if $bc$ is virtual, the case of equal private vertices still gives an enlarged demand between nonuniform owners. In the reversed case the triangle $bct$ would be an ordinary pair demand using $bt$ in $R$ and the unmarked position $bc$, again impossible.

Apply the cut of that theorem to the core owners with these enlarged demands. Every remaining demand involving a one-mark owner uses a virtual connector and two core edges, as in [the original reduction](flip.md). It follows that the total cost is at most $2(k-r-m)+2r+3m=2k+m$.

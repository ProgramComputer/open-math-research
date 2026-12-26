# Independent review of the one-mark extension

25 December 2026. Agent-assisted mathematical and readability review of [Exposing both choices of a one-mark owner](flip.md) for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I did not develop the argument. This review concerns a partial theorem. There is no Lean or Rocq verification.

## Verdict and scope

**Pass under the two stated hypotheses.** Fix a maximum packing of $k$ triangles in a finite simple graph. Choose some exceptional owners of type 3, and let $m$ count the remaining exceptional owners. Each chosen owner has at least one packed spoke, since three unused spokes would give a four-clique unit. Let $d$ count the chosen owners with one packed spoke and $r$ those with at least two. I call the latter the core. The hypotheses I checked are as follows.

1. Each unused spoke of a one-mark owner lies in no original unit and is a spoke of no other chosen owner.
2. At every core owner one can retain two marked positions including all positions of the enlarged pair demands, with the retained spokes pairwise distinct across the core.

The argument proves $\tau(G)\le 2k+m$. This gives Tuza's inequality when $m=0$ under these restrictions. I found no argument here that every graph has such a packing. No restriction on the multiplicity of the purchased one-mark spokes is needed.

I used the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md), [tip lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/path.md), [pair exchanges](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md), and [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md). I checked the transfer to the [redirected cut](redirect.md), [single-position correction](isolated.md) and [larger-label correction](blocks.md) below. The [priority cut](priority.md) supplies the terminology. Its separate numerical bound is unnecessary.

## 1. Payments and the enlarged system

For $D=abc$ with tip $t$ and only $ct$ packed, the opposite pair $ab,ct$ meets $D$ and all its pages. The first pair exchange puts every original pair demand involving $D$ on its sole mark $ab$. An unpaid three-owner demand involving $D$ must use $ac$ or $bc$. Its opposite spoke is unused, so localization forces the two other demand edges to be marked. If either were from a one-mark owner its purchase would already meet the demand. Both therefore belong to core owners. In fact the five-clique alternative requires the unused spoke to be packed, and the auxiliary-position alternative requires two other marks at $D$, leaving only the common-label alternative.

Consequently it suffices to include every triangle with two edges from different core owners and remaining edge in

$$
R^+=R\cup\bigcup_D\lbrace ac,bc\rbrace.
$$

Here $R$ deletes all exceptional edges from the original graph. No core edge belongs to $R^+$. The argument never needs the triangle or unit lemmas to hold for $R^+$ itself.

## 2. Switching one or several owners

Switching $abc$ to $abt$ keeps $ab$, releases $ac,bc$ and consumes $at,bt$. The last two were unused. Newly consumed edges are distinct across switches by hypothesis 1. The original owners of different switches are edge-disjoint, so the packing stays edge-disjoint with the same cardinality.

An old unit contains none of the released edges because those belong to exceptional owners. It contains none of the consumed edges by hypothesis 1. Thus its packed faces and unused edges remain unchanged. Each core owner's spokes are unchanged as well. Its packed spokes belong to old units, and none of its unused spokes can be consumed. In particular all three spokes belong to the new residual graph.

If a core owner entered a unit, its edges and therefore its three pages would also lie in the new residual graph. Each page would be in a unit, necessarily the unit of the core owner by its packed base edge. That unit would contain a packed spoke in an old unit. Distinct units cannot share a packed edge, and the old unit has kept its original packed faces. This is impossible. The core owner remains exceptional with its original tip by uniqueness. All marks, packing units of the marked spokes and opposite edges in those units are unchanged. This reasoning permits new units elsewhere.

An old residual edge persists unless consumed. A released edge is unused and hence residual. Each enlarged demand is therefore an ordinary pair in some configuration. The first pair exchange gives distinct four-clique units and a common opposite label. Both units already existed, since both spokes were originally packed in unchanged units. Their shared edge is consequently an old shared edge. Every collection of enlarged demands with a *single* connector can be exposed together.

For two different positions at one core owner, a common configuration suffices for the second pair exchange. With different connectors the two demands there would be edge-disjoint. In particular they cannot share the other owner edge, since the pair theorem allows only one demand between the same two owners in that configuration. For a common configuration to be unavailable, one connector must require a switch while the other would be consumed by that same switch. These are the only opposing constraints, since different switches are independent.

## 3. Checking the five-for-four exchange

The two opposing choices at $D$ give one edge of $\lbrace ac,bc\rbrace$ and one of $\lbrace at,bt\rbrace$. The clique on $a,b,c,t$ has all six edges in $D$ or $R$. A core owner meets it in at most one vertex. Each connector meets the common core owner $Y$, so the two connectors meet $Y$ at the same vertex. Interchange $a,b$ to obtain $ac,at$.

Now $Y=avw$ with $v,w$ outside that clique. The demands are $avc,awt$. The owners $Z=vcf$ and $W=wtg$ differ because $vc,wt$ are disjoint. They differ from $Y,D$ by edge-disjointness and the clique restriction. Write $y,s,u$ for the tips of $Y,Z,W$. The following table accounts for every edge of the replacement.

| Face | Edges in the removed owners | Other edges |
| --- | --- | --- |
| $avc$ | $av,vc,ac$ | none |
| $awt$ | $aw,wt$ | $at$ |
| $bct$ | $bc$ | $bt,ct$ |
| $vfs$ | $vf$ | $vs,fs$ |
| $wgu$ | $wg$ | $wu,gu$ |

The eight owner edges are distinct, and none belongs to $R$. The seven other edges all lie in $R$. The edges $at,bt$ are unused and occur in no old unit. They differ from $vs,wu$ because $v,w$ are outside the clique and from $ct,fs,gu$ because those are packed.

To check the remaining edges I use two consequences of the pair proof. Units through different vertices of one type 3 owner share no edge, and indeed their intersections are contained in its singleton tip set. If two distinct units share an edge then the private vertices of one have no neighbors in the private part of the other in $R$.

* The unit $T$ packing $ct$ is separated from units through $v,f$ using $Z$ at $c$, and from units through $w,g$ using $W$ at $t$. It can free $ct$ independently. In particular it cannot touch unused $vs$ or $wu$.
* Apply the first pair exchange in the configuration exposing $ac$ and separately in the configuration exposing $at$. Back in the original packing this gives $B=\lbrace w,y,p,q\rbrace$, $L=\lbrace f,s,p,q\rbrace$ and $A=\lbrace v,y,l,n\rbrace$, $M=\lbrace g,u,l,n\rbrace$. The packed spokes are $wy,fs,vy,gu$ respectively. We have $A\cap B=\lbrace y\rbrace$, $B\cap L=\lbrace p,q\rbrace$ and $A\cap M=\lbrace l,n\rbrace$.
* In fact $A\cap L$ and $B\cap M$ are empty. For the first assertion $p,q$ are outside $A$, and $f,s$ differ from $y$ and have no $R$-edge to $y$ by the private-parts rule for $B,L$. Every vertex of $A$ other than $y$ is adjacent to $y$ in $R$. The second assertion follows by exchanging the roles of the two pairs. Thus $L\ne M$. An intersection of $L,M$ is contained in $\lbrace f,s\rbrace$ and cannot contain both, since $fs$ is packed. So $fs,gu$ are distinct and can be freed separately in $L,M$. These changes can use $pq,ln$.
* A unit through $v$ cannot share an edge with $L$ by separation in $Z$. A unit through $v$ sharing an edge with $M$ must contain $v,l,n$, since $l,n$ are the only neighbors of $v$ in $M$ by the private-parts rule for $A,M$. It must then be $A$. But $s$ is outside $A$ as just proved. Thus any unit packing $vs$ is separated from both $L,M$. Likewise any unit packing $wu$ is separated from both. Units through $v,w$ are separated in $Y$. Repack the units packing these terminal spokes if needed, keeping $A,B$ unchanged.
* If $vs$ is unused, no other changed unit can contain it. Neither $L$ nor $T$ contains $v$ by separation in $Z$. The unit $M$ omits $v$ since $A\cap M=\lbrace l,n\rbrace$. A unit through $w$ cannot contain $v$. The same reasoning applies to unused $wu$. These exclusions also preclude a terminal spoke coinciding with $fs,gu,ct$. Finally $vs=wu$ would require $vs=vw$, an owner edge outside $R$.

Each changed unit thus has one edge to avoid and can keep its packing size. Unchanged units cannot conflict because any shared edge was originally unused. No additional distinctness assumption on $f,g,s,u$ is required. Five edge-disjoint triangles replace four, a contradiction. The common-connector lemma follows.

## 4. Compatibility with the cut

All random bits, requests and unit purchases can be taken in the original packing. I checked the places where the enlarged set of demands changes the inputs.

1. At an owner with demands on more than one position, compare each demand with one on another position. The lemma gives a single connector. Exactly one connector endpoint belongs to this owner, giving at most two triangles and thus exactly two demands, one per position. This proves the claim about retaining all needed positions when packed spokes in the core do not repeat.
2. If a demand joined two nonuniform owners, that demand and each owner's other demand would use the same connector. They coexist in one maximum packing. Each owner is still nonuniform there, so [the nonuniform exclusion](isolated.md#1-nonuniform-owners-form-an-independent-set) applies. Other demands in that configuration cannot undo the two witnessed positions. Hence the two incidence allowances of each nonuniform owner both go to uniform neighbors.
3. The face independence argument uses only the original residual graph and the unchanged core. In particular the equal-tip contradiction at a face uses an ordinary pair with a connector inside the original unit. The common-label conditioning and the improved two-position estimate use original four-cliques, the unique common neighbor property and the distinct retained spokes. These facts hold also for a nonuniform slot on that label. Extra one-mark purchases are separate and create no requests.
4. For a preferred edge $ab$ of $X=abx$ and an enlarged demand $abd$ with connector $ad$, choose a configuration exposing $ad$. The two units and both tips in [the opposite-face argument](isolated.md#2-independence-at-the-opposite-face) still apply. If a second core owner with a retained slot on that face contains $d$ and meets the face at $x$, the additional triangle $axd$ is in the enlarged system, contradicting uniformity there. A meeting at the tip of $X$ or at a label endpoint contradicts tip uniqueness in this configuration. The point is that the only extra demand used in the contradiction has the same connector $ad$. One does not need uniformity for every new pair outside the enlarged system. Applying the exclusion separately to each $d$ keeps all these vertices out of competing request owners, as needed for cancellations.
5. For [unblocked omissions](blocks.md#2-unblocked-omissions), an enlarged connector is disjoint from the core edge set. Thus an outside neighbor cannot attach at both ends of a preferred edge. For conflicting preferred edges $ab,ac$, a neighbor shared by both would repeat a nonuniform position at $a$, require an edge to be both a core edge and a connector, or give the additional demand $bcv$ through the same connector $bc$. The last demand is included by definition, since $bv,cv$ cannot belong to the same core owner when $bc$ is a connector. This would repeat a nonuniform position. These are precisely the tree and independence conditions used in the omission bound.
6. The original equal-bit core purchases meet every three-core demand and are never removed. The enlarged system handles every other unpaid interaction by Section 1. With the redirected cut and its two corrections, the unit budget, core payments, one-mark payments and remaining exceptional payments total at most

$$
2(k-r-d-m)+2r+2d+3m=2k+m
$$

in expectation. Separate charges remain upper bounds if purchased spokes coincide.

I reran the two local arithmetic checks with Python 3 and assertions enabled. Each comparison gave no differences.

```sh
python3 -B isolated-check.py | diff -u isolated-check.log -
python3 -B block-check.py | diff -u block-check.log -
```

These checks concern the existing cut arithmetic. The transfer and the packing exchanges above are written arguments.

## Readability

The temporary-packing idea separates the geometric proof from the eventual payments effectively. I recommend defining $R^+$ before the retention condition, emphasizing that only a single connector needs to be exposed at a time for the cut corrections, and adding the five-row edge table. The disjointness $A\cap L=B\cap M=\varnothing$ removes the hypothetical branches about $vs$ in $A$ and $wu$ in $B$. The budget identity also clarifies why one-mark owners do not consume a third payment. I found no unresolved mathematical objection.

# When two pages need one spoke

Supplement to [the direct exchange](direct.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). Use its notation. This checks the remaining obstruction to the structural lemma when arbitrary spokes repeat. There is no formal verification.

Two different owners through $z$ need the same spoke $zo$ in their proposed pages. Denote the common tip by $o$. The owners contain $zc,ze$, respectively. Therefore $c,e$ are distinct, $o$ is adjacent to both, and $ce$ is absent from $R$. Indeed an ordinary pair using $zc,ze$ would have equal tips. The same argument applies between any vertex of the first owner outside $z$ and any vertex of the second outside $z$. No such cross edge can belong to a third chosen owner either. Together with the two edges from $z$ it would form a three-owner demand with equal tips, contrary to localization. We have $o\ne t$, so $ao,bo,ct,et$ are absent from $R$ by uniqueness of the tips on $za,zb,zc,ze$. In particular $e,c$ do not belong to the labels $pq,ln$.

We keep the two demand triangles $zac,zbe$. Move one of the competing pages away from $z$, and adjust another page if necessary. The tables give the other triangles to insert. An ordinary connector needs no replacement page.

## 1. Two core owners at the repeated spoke

Here $Y=zcd$, $Z=zef$, $s=u=o$. Use the following pages.

| Owner | Page |
| --- | --- |
| $Y$ | $cdo$ |
| $Z$ | $zfo$ |
| $D=acw$ if present | $awv$ |
| $E=bey$ if present | $byv'$ if $bv'$ is unused, otherwise $eyv'$ |

The new edge to free is $co$. As in the [ordinary exchange with a repeated edge](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#a-repeated-edge-at-z), any unit through $co$ is separated from units through $z,d$ by $Y$. It is distinct from $M$ since $c\ne f$ and $ct$ is absent. It can share an edge with $M$ only through $o$, so omit $o$ in $M$ while freeing $fo$. This does not conflict with protection of an unused $wv$, since $w$ is not adjacent to $o$ by uniqueness on $cw$ in $D$. The same holds for $y$ relative to $o$ if $E$ exists.

If $ac$ is ordinary, free $ac,co$ together by the incident-pair rule. Only one changed unit containing $co$ is needed. If $D$ exists, units through $a,c$ are separated by $D$. Thus the normal changes at $a$ are compatible. If $be$ is ordinary, no unit through $be$ shares an edge with a unit through $co$. Otherwise $e,o$ would be in their respective private parts by absence of $ce,bo$, contrary to $eo$ in $R$.

If $E$ exists, only unused spokes are needed there, so there is no change through $b$. The unused $yv'$ is protected as in the main argument and cannot lie in a unit through $co$ because $y$ is not adjacent to $o$. The same applies to $bv'$ if used, because $bo$ is absent. If we use $ev'$, it lies in no changed unit. Indeed no unit through $z,c$ or $f$ contains $e$, nor does $L$. No unit through $a$ contains $e$ either. If $ae$ were in $R$ then the demand $zae$ would force $ze$ to have both distinct labels of $X$. In particular $v\ne e$ if $D$ exists. Hence $ev'$ cannot equal $wv$ either, since $w=v'$ would then require $e=v$, and $w=e$ with $v=v'$ would give $a,b$ a common neighbor other than $t$. All required edges are distinct.

## 2. A core owner and a one-mark owner at the repeated spoke

Interchange the two rows if needed. Now $Y=zcd$ and $E=zey$ have tip $o$, and $Z=bef$ has tip $u$. Use

| Owner | Page |
| --- | --- |
| $Y$ | $zdo$ |
| $Z$ | $bfu$ |
| $E$ | $eyo$ |
| $D=acw$ if present | $awv$ if $av$ is unused, otherwise $cwv$ |

Free $eo$ instead of another copy of $zo$. A unit containing $eo$ is separated from units through $z$ by $E$ and from those through $b,f$ by $Z$. It is distinct from $L$ since $e$ is not $d,o,p,q$. If it shares an edge with $L$ then omit $o$ in $L$. The protected edge $yo$ cannot be in $L$ because $y$ is not adjacent to $d$, by the same-tip exclusion on $Y,E$ at $z$. If $ac$ is ordinary, units through it cannot share an edge with a unit through $eo$ since $ce,ao$ are absent but $co$ is present.

If $D$ exists, its unused spoke $wv$ cannot be in a unit through $eo$ as $wo$ is absent. The rule in the main proof still protects $wv$ in $M$. No unit through $a$ now needs changing. The unused $av$ is safe if used, since $a$ belongs to no changed unit. In particular $a$ is absent from units through $eo$ because $ao$ is absent, and $A$ is unchanged. If instead we need $cv$, then $c$ also belongs to no changed unit. We have $zc,cd$ in $Y$, and $ce$ is absent. No unit through $b$ contains $c$, as $bc$ in $R$ would force two labels on $zc$ by the demand $zbc$. Finally $c$ cannot be in $M$. We have $ct$ absent, $c\ne u$ by absence of $ce$, and $c\ne f$ because a core edge $ce$ is impossible. These substitutions cause no duplicated edges. In particular $c$ differs from $y,o$.

## 3. Two one-mark owners at the repeated spoke

Here $D=zcw$ and $E=zey$ have tip $o$. The other core owners are $Y=acd$ and $Z=bef$, with tips $s,u$. The simple plan is to take $cwo,zyo,ads,bfu$. The reflected plan is $zwo,eyo,ads,bfu$. In the first we need $co$ instead of a second $zo$, and in the second we need $eo$.

A unit through $co$ is separated from those through $z$ by $D$ and through $a,d$ by $Y$. It cannot share an edge with $M$. Indeed neither $l$ nor $n$ is adjacent to $c$. Either adjacency would make that vertex the tip $s$ on $ac$ since it is adjacent to $a$, but $s$ lies in $L$ disjoint from $A$. The remaining edge $fu$ is packed. This unit through $co$ cannot touch $wo,yo$ since $cw$ is an owner edge and $cy$ is absent by the equal tips of $D,E$. The reflected plan has the analogous separations.

Thus the first plan can fail only through interference between freeing $co$ and freeing $bu$. No unit contains both, since $bo$ is absent. If one is unused, no change for the other can touch it. If both are packed, we need only avoid simultaneous use of a possible shared edge. By the incident-pair rule this is possible unless both packing units are four-cliques and the shared edge is opposite both $co,bu$. Here a unit packing $bu$ is not $B$, since $u$ lies in $M$, disjoint from $B$, so it has no shared edge with $L$ to avoid. The analogous obstruction for the reflected plan is between $eo$ and $as$.

### The double obstruction

Suppose both plans fail. Write $C,F$ for the four-cliques packing $co,bu$ with a common opposite edge, and $H,J$ for the four-cliques packing $eo,as$ with a common opposite edge. In particular $zo$ is unused because $D$ has just one packed spoke. The private-parts rule gives $ou,os$ absent. Switch also the page at $Y$ and pack

$$
zac,\quad zbe,\quad zwo,\quad eyo,\quad cds,\quad bfu .
$$

The required unit changes are in $H,F,L,M$ and in a unit $K$ packing $cs$ if that edge is packed. We check compatibility.

* $H$ is separated from $F,M$ by $Z$. It misses $p,q$ by uniqueness on $be$ and $u$ outside $B$, so it cannot share an edge with $L$. As above $F$ is not $B$. It is separated from $M$ by $Z$ and shares no edge with $L$. The units $L,M$ share no edge.
* Any unit $K$ containing $cs$ is separated from $L$ by $Y$ and misses $l,n$ as above, so it shares no edge with $M$. The only unit through $c$ sharing an edge with $F$ is $C$. Indeed the only neighbors of $c$ in $F$ are exactly the endpoints of the shared edge, and two units cannot contain the same triangle. But $s$ is outside $C$ since $os$ is absent. Likewise the only unit through $s$ sharing an edge with $H$ is $J$, and $c$ is outside $J$ since $ac$ is an owner edge. Neither $F$ nor $H$ contains $cs$, since $c$ is private to $C$ and $s$ private to $J$. Thus we can free $cs$, or leave it unused if already free.
* The unused $zo,wo,yo$ occur in none of the changed units. Indeed $K,L$ contain $s$ and $F,M$ contain $u$. None contains $o$. The unit $H$ contains $e$ and cannot contain $z,w,y$ by the two owner edges $ze,ey$ and absence of $ew$ by equal tips. The remaining edges $cs,bu,ds,fu,eo$ are distinct. In particular $cs$ is outside $L$ and $M$ and differs from $bu,eo$ by the preceding separations.

This replaces five owners by six triangles and preserves the count at all units. Every possible collision has now yielded an augmentation.

# Anatomy of the remaining request collisions

Historical motivation for Tuza #343. Sections 1 and 3 are discussed in the [review](paired-review/retirement-review/review.md). Section 2 is exploratory. For the current theorem use the [reduction without paired restrictions](resolve.md). No formal verification.

Assume one active leg per exposed owner and the three ranks, without the paired-support or exceptional-tip exclusions. All witnesses discussed here are internal ordinary contacts. Use the notation of the other notes. The obstructions below arise in the proposed procedure. They are not examples violating Tuza's conjecture.

## 1. A clean request opposed by an internally active leg

Suppose $abR$ can request $aT$ via a clean witness $aRS$ with partner $ahS$. Let $acT$ own $aT$ and suppose that $cTV$ is internal ordinary, with partner $cdV$.

**Claim.** Necessarily $d=h$. The leg $cT$ has only one internal contact. The requesting owner $abR$ has at most two internal contacts. If it has two, the second partner $ajP$ satisfies $bjT$ native, and $ajP$ has no other internal contact.

*Proof.* The case $d=b$ would give the second active leg $bV$ at $cdV$ via $bTV$. If $d$ differs from both $b,h$, exchange 3 forces $dbT$ native and hence both legs of $cdV$ active. Both are impossible at an exposed partner. This forces $d=h$. Holding the original witness fixed, the head $h$ determines the partner $chV$ and hence the opposite contact uniquely. Conversely holding $cTV$ fixed forces every clean partner of $abR$ to equal $ahS$.

There is at most one unclean partner, namely $ajP$ where $bjT$ is native. If $ajP$ has another witness then it is clean for $ajT$ by uniqueness of $bjT$. Applying the preceding argument to $ajT$ forces its partner also to be $ahS$. This would make $R,S,P$ an exterior triangle since $RS,RP,PS$ are all ordinary labels. $\square$

Thus any violation of the active-leg part of witness test 2 is concentrated at a leaf in the internal ordinary contact graph. A sole witness at the source itself can be handled by retiring it if the other conditions of the [leaf argument](retirement.md) hold. With two witnesses the unclean side is a leaf, a genuinely different case because it can borrow the very clean request that fails.

## 2. When two opposite requests coexist

Suppose two assigned clean requests at opposite legs of $acT$ arise from $abR$ and $cdP$, with partners $ahS$ and $ckQ$. The labels are distinct by assignment. Then the outside pairs $\lbrace b,h\rbrace$ and $\lbrace d,k\rbrace$ must intersect. Indeed disjoint pairs permit [exchange 4](../heads/REVIEW.md#2-rank-exchanges). More generally at each side collect the outside pair for each assigned witness clean for some alternate at this receiver. The two families of pairs are cross-intersecting. Each family forms a triangle-free graph since each outside head determines a unique owner and an exterior triangle is impossible.

This viewpoint separates a common incoming head, handled in [the packed-leg argument](packed.md) under a paired-dependency condition, from a common witness partner. If both families are large stars centered at a head absent from the receiving tip, all the incoming ends are leaves in these families. A source may additionally have one unclean partner outside its family.

## 3. Shape of a paired dependency at a common incoming head

Assume the local unequal-incoming test of [the witness replacement](witnesses.md). Suppose $acT$ has opposite issued clean requests from $ab$ and $cb$. Let $bhT$ be native, and let $ahS$ rely on the first request through a pairing $aRS$ with $abR$. Suppose $ahS$ has no assigned clean witness for $ahT$.

The only assigned contact touching $ahS$ is $aRS$. Indeed every other witness there is clean at $T$. In fact any additional internal witness at $ahS$ must use the same label as the clean $cb$ witness, since otherwise the unequal-incoming test and exchange 4 exclude the pair. Thus there is at most one extra internal label. If that label exists, write the $cb$ witness as $cPQ$ from $cbP$ with partner $ckQ$. Then $S\ne P$ since $bS$ would activate $bR$ via $bRS$, so $S=Q$. The extra $a$ contact uses $aP$ and $aS$. The $aP$ leg is already active on an owner other than $cbP$.

The difficulty is simultaneous retirement of many such $ah$ sources sharing one $ab$ partner. Distinct paired alternates may be at many tips. Charging one unit for each erased source is too expensive for a star, whose matching number is only one. The [leaf reserve](retirement.md) pays for an entire star using just one protected contact, and the subsequent [dynamic argument](resolve.md) extends this to the paired obligations considered here.

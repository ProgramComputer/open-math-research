# Independent check of the two head exclusions

29 December 2026 UTC. Agent-assisted mathematical review of the [proposed head extension](arrows.md) against [the local designation argument](../local/local.md), especially its Theorem 4. This is a partial result on Tuza #343. No Lean or Rocq verification. The new argument in [the supplementary note](matching.md) was developed during this review and received [a separate check](matching-review.md).

**Verdict.** The stated cover bound passes. The exchanges, designation choices and two cover estimates work with the proposed hypotheses. The wording about triangles with three arrows needs care. The arrow restrictions alone permit a directed cycle, but the packing rank rules out every head triangle with all three bases active. Below I prove this directly and check a sharp example with two active bases. I also verify that the common-end prohibition can be restricted to witnesses on distinct labels.

## 1. Scope and terminology

Let $F$ be finite and simple, $U$ the heads, $M$ a matching in $F-U$, and $x$ fresh with neighborhood $U$. Fix $q$ edge-disjoint triangles of $F-M$ each with exactly two heads, where

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

A native triangle $abR$ owns its base $ab$ and legs $aR,bR$. A contact $aRS$ is ordinary if its exterior edge $RS$ is outside $M$. A tip is exposed if incident with $M$. At every native owner with exposed tip at most one leg occurs in **any** ordinary contact. In the local designation procedure only, activity counts ordinary contacts whose two tips are exposed. An arrow $a\to b$ at $abR$ counts **all** ordinary contacts $aRS$. The distinction matters at the unexposed payment step.

The reviewed hypotheses forbid a common end $a\to h,c\to h$ when $ac$ is an edge. They also forbid $aT$ when $abR,ahS,bhT$ are native, $R,S$ are exposed and $aRS$ is ordinary. I call the latter the paired-support condition. For the weaker version of the first hypothesis used below, impose the following restriction only.

**Distinct-label condition.** If $a\to h,c\to h$ with $a\ne c$ have ordinary witnesses on different labels, then $ac$ is absent. Thus if $ac$ is present, every witness for either arrow must be on the same single label.

The conclusion remains $\tau(F+xU)\le 2q$. None of these versions applies to an arbitrary packing or proves the general conjecture.

## 2. Rank exchanges

I checked the following moves in $(F-M)+xU$ unless otherwise specified.

1. Any missing head base supplies a new triangle through $x$. In $F$, an exterior triangle or a contact with no packed leg would enlarge the fixed packing. For an ordinary contact with a single packed leg move its owner to its spoke triangle and add the contact. The base is unchanged, the spoke edges were unused and the contact uses just the released leg and two free edges. Thus every ordinary contact uses two packed legs.
2. Let a request on $aT$ come from $abR$ via $aRS$, with partner $ahS$. Both tips $R,S$ are exposed. The alternate $abT$ has $T\ne R$ by definition, and $T=S$ would activate the second leg $bR$ by $bRS$. If $aT$ were free, replace $abR,ahS$ by $aRS,xah,abT$. An owner $bjT$ of $bT$ moves to $xbj$. Its second head $j$ avoids $a$ by base uniqueness and $h$ by paired supports. All new edges are free or released and the gain is one.
3. Suppose $acT$ receives that request and $cTV$ is ordinary, with partner $cdV$. Both $b,h$ avoid $c$ because $ac$ already has an owner at $T$, and $d\ne a$ because $V\ne T$. The labels $RS,TV$ differ, so the distinct-label condition on $ac$ gives $d\notin\lbrace b,h\rbrace$. Replace $abR,ahS,acT,cdV$ by $aRS,xah,abT,cTV,xcd$. The two spoke bases have disjoint endpoints. The contacts do not share an edge even when $V$ equals $R$ or $S$. An owner of $bT$ has its second head outside $\lbrace a,c\rbrace$ by packedness and outside $\lbrace h\rbrace$ by paired supports. It moves to its spoke unless that head is $d$. Since a gain is impossible, $dbT$ must occur. Now $dTV$ is ordinary, giving contacts on both legs of $cdV$, so $V$ is unexposed. For fixed $cTV$ the owner at $cV$ gives $d$, then the owner at $dT$ gives $b$, and $ab$ gives the unique source. In particular a request at an exposed owner cannot have an opposite internally active leg.
4. For requests on opposite legs of $acT$ let the sources and partners be $abR,ahS,cdP,ckQ$. Suppose the two witness labels differ. All four outside heads avoid $a,c$ by base uniqueness. Each of $b,h$ differs from each of $d,k$ by the distinct-label condition on $ac$. The two pairs are internally distinct by uniqueness of $ab$ and $cd$. Remove those four owners and $acT$. Insert $aRS,cPQ,abT,cdT,xah,xck$. Additional owners of $bT,dT$ have disjoint base endpoints when distinct, since both have tip $T$. Move a common owner just once. Their bases avoid $a,c$ by packedness and cannot be $bh,dk$ by paired supports. The only conflicts are $bkT,dhT$. With $bkT$, remove it as well as the original five, then use $aRS,cPQ,abT,ckT,xah,xcd,xbk$. The alternate $ckT$ uses $cT,kT$ released by $acT,bkT$. The three spoke bases are disjoint and $dT$ is unnecessary. With only $dhT$ the symmetric list is $aRS,cPQ,ahT,cdT,xab,xck,xdh$. Each list gains one. Thus opposite requests would have to use one label.
5. At an unexposed owner $acT$, contacts $aTR,cTS$ on different labels have partners $abR,cdS$ with $b\ne d$ by the distinct-label condition. The partners avoid base $ac$ by uniqueness. Replacing the three owners by both contacts and $xab,xcd$ gains one. Consequently contacts on both legs can use only a single label.

The distinct-label condition is used in 3, 4 and 5 only with different labels. The paired-support assumption is used only at an actual attempt to free a leg at the requested tip.

## 3. Ordinary activity on all three sides is impossible

**Lemma.** Under the distinct-label condition, the packing with spokes forces a base without any ordinary contact on its legs in every head triangle. Neither exposure nor the paired-support assumption enters this lemma.

*Proof.* First consider a head triangle $abc$ with $a\to b,c\to b$. Write the owners as $abR,bcP,acV$. The three native tips are distinct because any two owners share a head. All witnesses for $a\to b$ and $c\to b$ must have the same label, necessarily $RP$. Both $bR,bP$ are present, so $bRP$ is an ordinary witness for $b\to a$ and $b\to c$. An arrow $a\to c$ now has to use $RP$ because of $b\to c$. This is impossible since $V$ is outside that label. The same argument excludes $c\to a$. Thus $ac$ is inactive.

If all three bases are active, the preceding paragraph shows that each head receives at most one arrow on the triangle. Three active bases force exactly three arrows in a directed cycle, say $a\to b\to c\to a$. Write the owners as $abR,bcP,caV$. Choose any ordinary witness at each arrow. A witness at $a$ cannot use label $RP$ since $bRP$ would give $b\to a$. Cyclically no two witnesses have the same label. The partner at each head $i$ has base $ih_i$ outside the cycle since the outgoing base has its owner and the incoming base has no reverse arrow. The heads $h_a,h_b,h_c$ are distinct by the distinct-label condition applied to these partner arrows.

Remove all six owners. The three witnesses use only their released legs and three distinct ordinary labels. The three triangles $xih_i$ have pairwise disjoint spoke edges and use the partner bases. The head triangle $abc$ uses the other three bases. The seven triangles contradict the rank with spokes. $\square$

This proves that the original proof's selected-witness exchange works. It also shows why a requested example with all three bases active cannot exist, even before the designations. Every base dropped in the spoke cover is supported and hence has an ordinary contact on one leg. The inactive base therefore covers each head triangle.

## 4. Checks on the inherited accounting

The algorithm assigns at most one contact to each ordinary label. Requests to opposite legs require different heads, hence different assigned labels, which step 4 excludes. Free legs cannot receive requests by step 2. An inactive designated leg of a nonidle exposed owner cannot receive a request by step 3. At an idle blocked owner, a prior request on the opposite leg persists. These observations justify the eligibility test and the two versions of the unblocked payments. In particular, a missed matching contact on an undesignated label must have an available idle allowance or it would still be eligible. Different labels consume allowances at disjoint tips.

For an unexposed owner without requests step 5 permits one payment. At a missed ordinary contact $cTV$ incident with a requested $acT$, step 3 forces $cdV$ unexposed. Since $cdV$ also missed it, the reverse step forces $aTV$. Thus all ordinary contacts on these owners use $TV$ by step 5. The two paid legs can be replaced by $TV$ without losing another ordinary contact. The uniqueness in step 3 bounds the marked sources by two per miss. No owner occurs in two missed contacts because its paid leg meets all contacts there and the opposite leg has only that label. With $r$ misses this saves at least $r$ purchases per cover. Retaining marked bases costs at most $2r$ in the spoke cover.

There is at most one blocked owner at a tip. An internal contact joining two remaining blocked legs must be its label's assigned contact since any assignment touching a blocked owner at either tip must use that same active leg and head. Hence an unsupported target is isolated in the original row graphs. No ordinary contact touching either blocked owner can connect two unsupported tips. Otherwise one of them would be supported. These facts justify both the live-row purchases and the deletions in the revised row graphs.

For each matched source $abR$ and target $afP$, the alternate $abP$ uses the released source base, the target leg and $bP$. The last leg is inactive and either free or owned by an unblocked owner since $b\ne f$. Targets occur at distinct tips. Thus displacements are distinct, one per nonfree leg, and the revised list at each tip has at most one available leg. Ordinary matchings in these lists have distinct labels and avoid designated labels. Writing $D$ for blocked owners minus designations, $p$ for the bipartite matching size, $g$ for free cases and $m'$ for the sum of revised matching numbers, the comparison packing has $q-D+g+m'$ members in $F$. Hence $g+m'\le D$.

The revised graphs retain all original edges and contain every missed internal contact in the base cover. A removed target leg had no blocked partner and cannot have a displaced partner at another selected tip by the unsupported-tip observation. Any unpaid ordinary leg of a displaced owner is the newly listed one. The row graphs have no triangle since an exterior triangle would already increase the rank of $F$. At a matched edge of a maximum matching, one endpoint has no unmatched neighbor. Otherwise two different such neighbors give an augmenting path and a common one gives a triangle. Omitting one such endpoint from the set of matched vertices saves one payment in each nonempty graph. At least the $k$ original live rows remain nonempty. The resulting estimates are

$$
C_{\mathrm{spoke}}\le 2q-D-r+k+p+2r,\qquad
C_{\mathrm{base}}\le 2q-D-r-(p-g)+2m'-k.
$$

The first cover includes the inactive base from Section 3 on every head triangle. The second keeps all bases. The sum is at most $4q-g$, as claimed.

## 5. Exact examples and limits

Run the independent [checker](check_heads.py) with Python 3.10 or later and assertions enabled. It uses only the standard library.

~~~sh
python3 -B check_heads.py | diff -u check_heads.txt -
~~~

Expect no difference from [the recorded output](check_heads.txt). The script reconstructs every triangle from graph edges. To compute the packing number it skips a triangle or takes it and removes all triangles sharing an edge. For the cover number it branches on the three possible edges meeting a remaining triangle. Both recursions exhaust their choices and memoize the smaller instances.

| Example | $\nu(F)$ | $\nu(F-M)$ | $\nu((F-M)+xU)$ | $\nu(F+xU)$ | $\tau(F+xU)$ |
|---|---:|---:|---:|---:|---:|
| Two active bases | 5 | 5 | 5 | 6 | 7 |
| One shared label | 5 | 5 | 5 | 6 | 7 |
| Paired supports fail | 3 | 3 | 3 | 4 | 5 |
| One shared partner on distinct labels | 14 | 14 | 14 | 18 | 18 |

1. Take $abR,bcP,acV,adS,beT$ and an extra leg $eU$, with ordinary labels $RS,PT$ and matching labels $PR,SV,TU$. Here the letter $U$ in a label denotes a named exterior tip. The exposed owners on $abc$ have precisely the arrows $a\to b,b\to c$. All three matching labels have contacts. This attains the two-base limit under the original hypotheses.
2. Take $abR,bcP,acV,adP,ceR$ and $aW$, with ordinary label $PR$ and matching label $VW$. The common end $b$ at $a,c$ has just one witness label. Both corresponding owners are unexposed. This separates the distinct-label version from the original rule.
3. Take $abR,acS,bcT$ and $aT,bP$, with ordinary label $RS$ and matching labels $PR,QS$. The designation $bPR$ can support $abR$ via $aRS$. Its alternate $abT$ requests the free leg $aT$. This disproves packedness if paired supports are simply deleted. The cover bound still holds in this example.
4. The [supplementary argument](matching.md) treats a shared partner on distinct labels. Its example has two genuinely dropped triangles. The script checks the repair and the associated comparison packing directly.

The examples verify particular graphs. The universal conclusion rests on the exchanges and accounting above. I recommend stating the full hypotheses alongside the proposition, replacing the ambiguous sentence about three arrows with Section 3's inactive-base lemma, and distinguishing an obstruction to an exchange from a violation of the cover bound.

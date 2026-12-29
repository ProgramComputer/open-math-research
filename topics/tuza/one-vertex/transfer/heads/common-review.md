# An independent check and a shorter proof for a common head

29 December 2026 UTC. Agent-assisted mathematical review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification.

**Verdict.** The [common-head argument](common-head.md) passes. I checked the inherited exchanges, local payments, matching changes, packing disjointness and both costs against [the head review](REVIEW.md), [the exceptional pair argument](matching.md) and [the local theorem](../local/local.md). The proof below needs one maximal matching of the link. Its key change is to save a payment in the base cover when a peripheral matching loses its only pair. It also explains why either direction on the edge joining the center to the second peripheral head suffices.

## 1. Scope and inherited estimates

Let $F$ be finite and simple, $U$ its heads, $M$ a matching in $F-U$ and $x$ a fresh vertex with neighborhood $U$. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

and fix a packing in $F-M$ of $q$ owners $abR$ with heads $a,b$ and exterior tip $R$. An owner has base $ab$ and legs $aR,bR$. A contact $aRS$ is ordinary if its label $RS$ is outside $M$. A tip is exposed when incident to $M$. At each owner with exposed tip at most one leg may belong to any ordinary contact. Write $a\to b$ if $aR$ belongs to an ordinary contact on the owner $abR$.

* If $a\to h,c\to h$ have witnesses on different ordinary labels and $ac$ is an edge, its owner must have an exposed tip whose only head neighbors are $a,c$.
* If $abR,ahS,bhT$ are owners with $R,S$ exposed and $aRS$ ordinary, then $aT$ is absent.

Use the designations and unexposed payments of the local theorem, Theorem 4. The first hypothesis above suffices for the common-end exclusions used in those rank exchanges. Each such exclusion concerns the base of a request recipient or of an unexposed owner. The exceptional owner cannot receive another base's alternate at its tip and is exposed. The second hypothesis excludes a collision when an additional owner moves to its spoke. Activity in the payment procedure uses only ordinary contacts with **both** tips exposed.

Let $B_i$ be the bipartite graph in row $i$ between unmarked supported blocked sources in a live row and unsupported blocked targets. An edge from $ijR$ to $ifP$ requires the alternate $ijP$ and an inactive $jP$. Use the alternating-path minimum cover of each $B_i$ from Lemma 2 of the exceptional pair argument. Write $p_i$ for its size and $p=\sum_i p_i$. Each dropped base $ij$ has source in row $i$ outside that cover and has direction $i\to j$. A maximum matching in its row can leave the source free. Call a head triangle missed when all three bases drop.

**Proposition.** If every missed triangle contains the same head $a$, then $\tau(F+xU)\le 2q$.

Suppose we select $t$ edge-disjoint missed triangles, and a comparison matching of size $p'$ in the union of the $B_i$ avoids all their sources. Let $D$ be the number of blocked owners minus the number of designations, $k$ the number of live rows, $r$ the number of unexposed misses and $g$ the number of free incoming legs of comparison pairs. The revised row graphs $H'_i$ retain all original row edges since each removed target was unsupported. Write $m'=\sum_i\nu_2(H'_i)$, where $\nu_2$ denotes ordinary matching number. The comparison packing in $F$ uses bases only of unblocked owners and selected sources. Thus the $t$ triangles can be added and $g+m'+t\le D$.

Count changes $c$ against the original spoke estimate and savings $e$ against the original base estimate for this comparison matching. These estimates allow one payment per unblocked exposed owner, omitting displaced owners only in the base estimate. The unexposed procedure saves $r$ payments in each estimate and charges at most $2r$ marks in the spoke cover. Consequently

$$
\begin{aligned}
C_{\rm spoke}&\le 2q-D+r+k+p+c,\\
C_{\rm base}&\le 2q-D-r-(p'-g)+2m'-k-e,\\
C_{\rm spoke}+C_{\rm base}&\le 4q-g+c-e+p-p'-2t .
\end{aligned}
$$

## 2. One matching of the link

Put $yz$ in the link whenever $ayz$ is missed. Choose any maximal matching of the link and take its $t$ corresponding triangles. Restore the two bases $ay,az$ for each. Maximality covers every missed triangle, at an initial charge of $2t$. The source on $yz$ need not have its base restored.

In row $a$, all required sources have already had their bases restored. To get the full saving for any lost pairs, hold fixed the original payments and matching on the unreached part of the alternating search. Every unreached left vertex remains paid. No edge goes from a reached left vertex to an unreached right vertex. In the reached part delete the required left sources, which were reached because they dropped. Use a new maximum matching and minimum cover there. Every removed source has its base, and all other obligations remain covered. No formerly retained base drops, since the old reached part paid only right vertices. If $p_a'$ is the new matching size in the row, the spoke cost falls by $p_a-p_a'$.

Outside row $a$ a participating row sees required sources from one selected triangle only, since the link edges form a matching. A single required source is freeable by a maximum matching. For two required sources first leave one free, then discard the pair at the second if necessary. This costs at most one pair. Such a loss can occur only in a row $y$ with $y\to a$ and $y\to z$. We check that in every row with a loss, one further saving is available. These operations apply to the original $B_i$ and do not change the comparison matching in any other row.

### Case A. The original row matching has at least two pairs

Let $m_y=\nu_2(H_y)$ for the original ordinary row graph. If $m_y\ge3$, save one in the base estimate. Indeed a triangle-free graph with matching number $m\ge3$ has a vertex cover of size at most $2m-2$. In a maximum matching each matched edge has an endpoint with no unmatched neighbor, since two distinct such neighbors give an augmentation and a common one gives a triangle. Among three chosen endpoints two are nonadjacent. Omit these two from the matched vertices. This argument applies to $H'_y$, which retains the old edges and is triangle-free since an exterior triangle would violate $\nu(F)=q$. It improves the allowance $2\nu_2(H'_y)-1$ by one.

If $m_y\le2$, retain every base in row $y$ in the spoke cover. Omit its spoke, supported active-leg purchases and bipartite payments. Cover $H_y$ with at most three vertices by omitting one of the endpoints above from a maximum matching's vertices. The original estimate traded each supported purchase for its base, plus the spoke and $p_y$ payments. It also charged one for the restoration of $ay$. The new cost relative to that estimate is at most $3-(1+p_y+1)\le-1$. Marks can only improve the saving.

All unblocked payments stay in place. Internal ordinary contacts between blocked owners in this row are covered by the row cover. Other internal ordinary contacts with one such blocked owner have an unblocked active leg. Every alternate of a source in row $y$ now has its base. A dropped source in another row still has its same-row obligation met or has the opposite unblocked active leg paid. Matching labels and all unexposed payments are unchanged.

### Case B. The original row matching has one pair

Here a loss means every edge of $B_y$ meets one of the two required sources, those on $ya,yz$. Both have neighbors since either source can individually be left unmatched. Two distinct target choices would give two pairs. Both therefore meet the same unique target $yfP$. In particular $aP,zP$ are present and inactive, and $f\notin\lbrace a,z\rbrace$ by base uniqueness.

The third dropped base $az$ has a blocked owner. Its own tip differs from $P$, because $yfP$ is the only blocked owner there. Consequently $azP$ is an alternate. Write $i$ for the tail on $az$, either $a$ or $z$. The source of $az$ requested $iP$. The request exchange gives a packed $iP$ whose owner is idle since $iP$ is inactive. This owner is unblocked, and $P$ is on a designated matching label.

**Omit this idle allowance from the base estimate.** It was counted there. The owner cannot be displaced, because any selected pair at $P$ would use its unique blocked target in row $y$, which has just lost its only pair. Nor is the owner part of the unexposed cancellations. All bases are kept in this cover, so no request payment is needed. The matching label at $P$ is designated and paid. There is no internal ordinary contact on either leg of this idle owner. Every ordinary contact involving an unexposed tip is already covered by the unexposed payments, including after their label replacements. Hence the omission leaves no unpaid obligation. Different losing rows yield distinct tips, since a blocked target has only one remaining row. Each saving concerns a different allowance.

Every loss outside row $a$ now cancels against a saving. The central loss cancelled directly in its own bipartite cover. Therefore $c-e+p-p'\le2t$, so one cover costs at most $2q$. This proves the proposition. $\square$

## 3. Check of the longer construction

The earlier proof also works. Its first row changes preserve unblocked active payments in every row. When the second alternative of its Lemma 1 removes a spoke allowance, all requests using that allowance come from a row now retaining every base. Its Lemma 3 provides distinct such allowances because each predecessor can occur only once and has a target in its own row. In the augmented graph all old edges meeting the deleted sources are already covered by restorations. New left vertices for incoming ends and new right vertices for tails represent disjoint head sets. The resulting matching really does give disjoint link edges. Removing the new pairs leaves the required central sources unused. The accounting has the correct signs for both matching losses. No hypothesis of an outgoing edge at the common head is needed in either proof.

This is a sufficient condition for the stated transfer problem. It leaves unrestricted matching transfer and Tuza's conjecture open.

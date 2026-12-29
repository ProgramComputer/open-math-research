# Independent review of the degree-two row argument

29 December 2026. Agent-assisted mathematical review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). This is a review of an incremental partial result. I also reviewed the preceding [two-cover construction](../fund-review/review.md) and [shared-label argument](../fund-review/shared-review.md). No Lean or Rocq verification.

**Verdict.** [Theorem 1](../../degree.md) passes at the [recorded input versions](inputs.sha256). The revised proof resolves my initial objection about coincident tips in Lemma 3. The argument removes the strict expansion hypothesis from the shared-label result. The [degree-one examples](weak.md) illustrate why further changes are necessary.

## 1. Scope

The [original stronger transfer question](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17) asks for an edge cover of all triangles of $F+xU$ of size at most $2q$ under the hypotheses in that source. Write $K=(F-M)+xU$. Equality of the three packing numbers at $q$ forces every maximum packing of $F-M$ to use every head edge. Otherwise an unused head edge together with its two fresh spokes augments it in $K$. The fixed native packing therefore accounts for all head edges, exactly once each. An exterior triangle in $F$ would augment that packing. An ordinary contact must have both legs packed. With neither packed it augments directly, and with only one packed it replaces its owner while freeing its base for a spoke triangle in $K$.

The extra assumptions are an all-native packing, the one-active-leg restriction, the equality involving $K$, and minimum ordinary degree two on active legs. The conclusion is

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J)
$$

for some head subgraph $J$. It implies the desired transfer if Tuza's inequality holds for smaller graphs, since $x$ is absent from $J$. The unrestricted transfer and general conjecture remain open.

## 2. Classification and isolation

The [earlier classification](../../core.md#6-what-the-reduced-rows-rule-out) uses strict expansion to rule out a four-cycle. Before that exclusion it needs only the two-neighbor property, triangle-freeness and cross-intersection. The [shared-label proof](../../shared.md) now specifies an idle receiver, as required for the argument excluding its heads from the two families. Its cross-intersection proof and the earlier packed-leg exchange apply. The one- and two-head conclusions survive. When a clean matching of size two exists on each side, both matchings cover the same four vertices. Every dirty neighbor of an incoming vertex is itself incoming, so all neighbors of an incoming vertex lie there.

For at least three incoming vertices, the ordinary edges of each row on those four vertices form a four-cycle. Each edge touches an incoming vertex. A clean edge of the opposite matching would miss its mate, so the two cycles consist of their respective clean matchings and a shared third matching. Some edge of the shared matching must be dirty, since otherwise disjoint shared edges in opposite rows violate cross-intersection. This gives the names in Lemma 2.

I checked the three augmentations for a missing native $hkT$. The initial six deletions release all the required bases and legs except the assumed free $hT$. The two ordinary labels cannot agree. They use the same outside head at different tips, which would make the edge joining those tips activate both legs of a native. This reasoning also applies to the two labels in the last exchange. A packed $hT$ must have partner $i$ outside the six displayed heads. For an active $iT$ or $jT$, a second neighbor permits choosing the extra partner $u$ different from $k$. Its leg at $T$ is absent by the one-leg condition. Even when $kT$ is absent, the explicit exclusion of $k$ keeps the extra spoke available. The additional label uses $T$, previously absent from the ordinary labels. Thus the two eight-to-nine exchanges are disjoint as claimed. Interchanging rows together with $h,k$ or with $b,j$ preserves the displayed cycles. When $kT$ exists, the first interchange gives the conclusion for it as well.

For Lemma 3, $hB,jB$ are absent because the ordinary labels $BH,BJ$ would activate both legs of $ahH,ajJ$. This is essential when $B$ may equal a tip of the second cycle. Base uniqueness alone does not exclude $czB$ with $z=h$ or $z=j$. The revised proof establishes those absences first. Now a packed $cB$ can move to $xcz$ without meeting $xah$ or $xbj$, since $z=a,b$ are also impossible. The resulting gain rules out $cB$. Applying this to all endpoints uses both dirty matching pairs.

For the second exchange the two witnesses $azA,alL$ come from outside an entire four-cycle component. Their outside heads avoid the cycle vertices and the receiver heads. Their tips avoid $B,T$ by packing. The absence of $a$ on the opposite cycle prevents coincident ordinary labels. A possible owner $ziB$ has $i$ different from $l$ by cleanness, from $a,b$ by packing, and from $c,h,j$ by the absences already proved. The move to $xzi$ therefore conflicts with none of $xal,xbj,xch$. These arguments establish isolation even when the same component is marked at several receivers.

## 3. Cover and packing checks

* At a doubly dirty receiver all sources are marked, so discarding the demands there is safe. Every other two-sided classification must use the original sets before restricting availability. The larger single-dirty case has the other idle owner $bjT$. It can use rule C and cannot occur at rule D.
* In rule D deletion of active other legs acts on identical incoming sets on both sides. An ordinary target thus had all its original demands on the remaining leg. This is what protects the spoke cover if a marked permanent displacement loses its active payment there. An unmarked dropped source cannot demand a marked active leg by Lemma 3. A blocked owner in rule A causes no gap at an idle receiver because both idle legs were bought. At a deferred target no active payment at that tip is lost.
* Every displacement replaces an idle entry. All existing ordinary edges persist, and every temporary edge in an unmarked component has both endpoints permanent after promotion. No edge crosses the marked boundary, since whole components were marked. At termination all provisional displacements are unmarked. The marked list for the second comparison is therefore obtained by adding precisely the effects of the waiting steps to the permanent marked list.
* The base cover pays at most $2m-k$ outside the marked parts by the triangle-free matching bound. Marked parts are bipartite and cost $m_1$ on temporary lists and $m_0$ on permanent lists. In the spoke cover exactly $s$ marked permanent displacements lose their active allowance and never enter the source count. Available sources number $N+(p-g-s)-p-w=N-g-s-w$. The final bipartite cover costs $l$ relative to dropping them all. Substitution gives the displayed cost $4q-2D+2g+2m+m_0+m_1+r+\tau(J)$.
* Restore each distinct missing opposite base once. In the first comparison choose only one waiting witness per restored base. The three classes of head edges are disjoint by idle status, reserved source status and actual dropping. Target tips and source bases are distinct, so the $r$ new head triangles are edge-disjoint and avoid $J$. In the second comparison the waiting steps exchange one native for one alternate at each waiting tip and use no base of $J$. The sole entry per tip ensures that no two selected ordinary contacts use the same label, including contacts from different rows. Both comparisons leave the same $J$ free. Their ranks add to $2g+2m+m_0+m_1+r+2\nu(J)\le2D$, precisely the needed saving.

## 4. Reproduction

Use Python 3.10 or newer with assertions enabled, the standard library and the files in [inputs.sha256](inputs.sha256). I used Python 3.13.5. From this directory check the recorded versions, reproduce the supplied checker and run the independent tests.

~~~sh
shasum -a 256 -c inputs.sha256
python3 -B ../../degree.py | diff -u ../../degree.txt -
python3 -B check.py | diff -u check.txt -
~~~

All digests matched. Both differences were empty. The supplied checker reconstructs the covers and comparisons on its examples. Its larger-case branch checks that all incoming legs are active or in idle owners. The mathematical argument also needs the specific idle pair $bjT$ to exclude rule D. The [independent checker](check.py) checks that point directly on the two larger unmarked examples.

The independent run uses the [earlier separate solver](../audit.py) and no routines from the argument under review. It enumerates all labeled four-vertex triangle-free supports satisfying the stated local degree, matching and cross-intersection conditions, including optional edges between nonincoming vertices. There are 96 ordered cases with two incoming heads, 24 with three and 18 with four. It optimizes the local packing over all triangles for 21 configurations, including identifications of the extra contact tip with old tips when native packing permits this. The local rank increases in every case. It also reconstructs the three ranks and row conditions in the five new examples of ranks 11, 12, 17, 20 and 26. The [output](check.txt) includes separate boundary tests. These finite checks complement the general mathematical proof.

**Integration note.** The coordinator adapted the paths for the research branch, standardized Markdown and regenerated the input digests for these files. The source question is linked at its original repository. The shared-label result now explicitly imposes the qualification from its review.

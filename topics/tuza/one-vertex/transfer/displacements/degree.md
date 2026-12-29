# Minimum degree two in the ordinary rows suffices

Partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Independent agent-assisted review. No Lean or Rocq proof.

## 1. Statement and roadmap

Use the graph, packing, rank and one-leg hypotheses in [Section 1 of the two-cover proof](fund.md#1-purpose-and-statement). Thus $F$ is a finite simple graph, $U$ its set of heads, $M$ a matching among the exterior vertices and $x$ a new vertex adjacent precisely to $U$. A fixed packing in $F-M$ consists of $q$ native triangles on two heads and one exterior tip. Assume

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

An ordinary contact has one head and an exterior label outside $M$. A leg is active if it belongs to any ordinary contact. Every native owner has at most one active leg. An owner having none is idle. The ordinary row at $a$ has a vertex for each active $aR$ and an edge for each ordinary $aRS$. When convenient identify its vertex $aR$ by the other head $b$ of its owner $abR$.

**Theorem 1.** Assume every active vertex has degree at least two in its ordinary row. There is a graph $J\subseteq F[U]$ such that

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J).
$$

The ordinary rows may share labels. There is no expansion condition.

The minimum degree assumption supplies the clean witnesses used in [the shared-label argument](shared.md). Without strict expansion, some receivers have more incoming heads. We first describe those additional cases. The only dangerous case uses two entire four-cycle components. A local exchange shows that each such component can be withheld from issuing demands without creating holes in the external payments. A final pair of packing comparisons pays for its vertex covers even when several waiting displacements land in the same component.

The proof below specifies changes to [Sections 2–7 of the two-cover proof](fund.md#2-the-fixed-demands). As there, one can expose all tips by completing $M$ with exterior pendant edges.

## 2. What remains without expansion

For an active owner $abR$ at $aR$, an alternate $abT$ gives a demand on $aT$ with other leg $bT$. At first consider all such demands. Every demanded leg is packed and has no active opposite leg by [Lemma 3 of the crown argument](core.md#6-what-the-reduced-rows-rule-out). The proof of that lemma uses only minimum degree two and the rank and one-leg hypotheses.

Fix an idle native $acT$ receiving demands on both legs. In either row take the clean edges incident with incoming heads as in [Proposition 1](shared.md#1-purpose). By that proposition the two edge families are cross-intersecting. The proof of [Theorem 4 of the crown argument](core.md#6-what-the-reduced-rows-rule-out) therefore applies up to the point where it excludes a four-cycle. Its singleton and two-head cases remain unchanged, including the final exchanges as justified in [Corollary 2](shared.md#4-consequence-and-check).

**Lemma 2.** The two sets of incoming heads are equal. In addition to the singleton and paired paths in the earlier classification, only the following case is possible.

There are four outside heads $b,h,k,j$, three or four of them incoming. In the notation below the rows contain ordinary four-cycles in the order shown. Each entry denotes an active leg by giving its native owner.

| Row | First | Second | Third | Fourth |
|---|---|---|---|---|
| $a$ | $abB$ | $ahH$ | $akK$ | $ajJ$ |
| $c$ | $cbR$ | $ckS$ | $chU'$ | $cjV$ |

Write $U'$ for an exterior tip, distinct from the set $U$. There is a native $bjT$ and $hT$ is present. Each incoming head has degree exactly two within its entire ordinary row. If $hkT$ is not native then $bjT$ is idle, and each of the other incoming legs is packed in an owner whose opposite leg is inactive.

*Proof.* In the four-vertex part of the earlier proof, each row contains a two-edge matching of clean edges. The two matchings are different. The incoming heads in both rows are precisely the vertices of the common four-set with a leg at $T$. Each incoming vertex has all its neighbors in that set. If at least three vertices are incoming, both rows induce four-cycles. Indeed the three incoming vertices must span a path by their minimum degree within the set and triangle-freeness. Its two ends must both meet the fourth vertex.

Neither row uses a clean edge of the opposing matching. Thus each row consists, on these vertices, of its own matching and the third perfect matching of the four-set. Each of the latter two edges touches an incoming vertex. They cannot both be clean, for they would give disjoint clean edges in opposite rows. Name a dirty one $bj$ and label the other $hk$ with $hT$ present. This gives the displayed rows.

Suppose $hkT$ is not native. If $hT$ were free, remove

$$
ahH,\ akK,\ acT,\ bjT,\ chU',\ cjV
$$

and insert

$$
aHK,\quad cU'V,\quad ahT,\quad cjT,\quad xak,\quad xbj,\quad xch.
$$

The ordinary labels differ since the outside head $h$ occurs on both edges. As in [Corollary 2](shared.md#4-consequence-and-check), equal labels would force either a reused native leg or an ordinary contact activating a second leg. This augments the packing. Thus $hT$ has an owner $hiT$ with $i$ outside the displayed six heads.

If $iT$ is active, choose an ordinary $iTP$ with partner $iuP$ such that $u\ne k$. This is possible by minimum degree two. Also $uT$ is absent since otherwise $uTP$ activates the second leg of $iuP$. Perform the preceding exchange, removing $hiT,iuP$ as well and adding $iTP,xiu$. The new ordinary label uses $T$ and the new spoke is disjoint from the others, so this again augments. Interchanging $h,k$ and the two rows gives the assertion for $kT$ if present.

Finally suppose $jT$ is active. Take $jTP$ with partner $juP$, $u\ne k$ and $uT$ absent as above. Remove

$$
abB,\ ahH,\ cbR,\ ckS,\ acT,\ bjT,\ hiT,\ juP
$$

and insert

$$
aBH,\quad cRS,\quad jTP,\quad ahT,\quad cbT,\quad xab,\quad xck,\quad xhi,\quad xju.
$$

The first two labels differ because the corresponding outside pairs share $b$. Again this augments. Exchanging $b,j$ and the two rows gives the same contradiction if $bT$ is active. $\square$

## 3. Isolating the two four-cycles

When both $bjT$ and $hkT$ are native, all four heads are incoming. Hence the displayed four-cycles are entire components in their respective ordinary rows. Mark both components for every such occurrence. A component may be marked more than once. We will not drop the base of any marked vertex or allow it to serve as a source.

The concern is that some active legs inside a marked component will no longer be bought in the spoke cover. A demand from an unmarked source reaching such a leg would invalidate this saving. The next lemma excludes precisely that event.

**Lemma 3.** No demand from outside a marked component reaches an active leg in it.

*Proof.* Work with the two rows of Lemma 2, both native pairs at $T$ present. By symmetry it suffices to prove the assertion for $aB$. The two common matching pairs $bj,hk$ can be interchanged while preserving the row orders up to reversal and rotation. The roles of $a,c$ can also be interchanged.

First $hB,jB$ are absent, since $BH,BJ$ are ordinary labels and those legs would activate both legs of $ahH,ajJ$ respectively. We claim that $cB$ is absent. Otherwise delete $abB,ahH,cbR,cjV,acT,bjT$ and insert

$$
aBH,\quad cRV,\quad cbB,\quad abT,\quad cjT,\quad xah,\quad xbj.
$$

If $cB$ has owner $czB$, move that owner to $xcz$ as well. Its other head $z$ avoids $a$ by uniqueness of the base $ac$ and $b$ by ownership of $bB$. It avoids $h,j$ by the preceding absence of $hB,jB$. The ordinary labels differ since the outside pairs share $b$. This augments. The same proof excludes $c$ on the other tips of the first cycle and $a$ on the tips of the second.

Suppose now $azA$ outside the marked component demands $aB$. Choose a clean witness $aAL$ with partner $alL$ so $zlB$ is not native. The choice follows from minimum degree two and uniqueness of an owner at $zB$. The heads $z,l$ avoid $b,h,k,j$ by uniqueness of the bases at $a$, and avoid $c$ since $acT$ is idle. Delete

$$
azA,\ alL,\ abB,\ acT,\ bjT,\ chU',\ cjV
$$

and insert

$$
aAL,\quad cU'V,\quad azB,\quad abT,\quad cjT,\quad xal,\quad xbj,\quad xch.
$$

If $zB$ has owner $ziB$, move it to $xzi$ as well. Indeed $i\ne l$ by cleanness, $i\ne a,b$ by the owner at $aB,bB$, and $i\ne c$ by the first paragraph. The absence of $hB,jB$ gives $i\ne h,j$. The ordinary labels differ since $a$ is absent from the tips of the second cycle, and $A,L$ differ from $B$ by the native owner there. These exchanges again augment. $\square$

## 4. Label decisions and steps

Keep the payment rules [A–D](fund.md#3-settle-most-matching-labels) with the following precise convention. At a receiver $acT$ giving the two marked components of Section 3, discard every demand on $aT,cT$ from the start. All such demands have their sources in the two marked components by Lemma 2. At **every other receiver** use the full sets of demands to classify the label, including demands from sources which will never be available. The algorithm only uses available sources when selecting steps or deciding which deferred labels to designate.

For labels of type C the new three- or four-head case with $hkT$ not native can be treated exactly like the old case with all incoming legs already paid. Indeed $bjT$ is idle, and each other incoming leg is active or belongs to an idle owner by Lemma 2. Thus at such an idle receiver we can omit both receiver legs in the spoke cover, paying all other idle legs. When no such case or old fully paid case occurs, the original argument with one payment per idle owner applies. A receiver of the discarded kind requires no payment.

At a type D label the sole idle owner can never have the new undischarged three- or four-head case, since $bjT$ would be a second idle owner. Thus [Section 4](fund.md#4-the-one-idle-owner-labels) applies. We use one detail later. Whenever the third rule of that section makes an ordinary target, **all original demands there were on the remaining leg**. Indeed at any two-sided receiver the incoming sets were identical before deleting demands with active other leg. This deletion acts identically on both sides. Consequently it cannot give just one nonempty side from two. We have discarded entire sets of demands only at the marked receivers, which never become targets.

Use the [rounds of Section 5](fund.md#5-choose-alternates-together) with these modifications.

1. Ignore the ordinary edges in marked components when testing which rows are live. In a live row take only unmarked blocked active owners as source places, along with the unmarked permanent displacements.
2. Promote every free step as before. For a displacement in an unmarked component use the original simultaneous promotion test, looking for a temporary ordinary edge at its displaced entry.
3. Promote every matched step to an ordinary target that displaces an owner in a marked component. Keep its new entry on the permanent lists. This displacement never gives a source place. Conversely a waiting step with displaced entry in a marked component stays waiting throughout.

All earlier permanent unmarked edges survive. Every displacement is at a new tip and removes only an idle entry. New temporary ordinary edges in unmarked components survive since their temporary endpoints are all promoted. Therefore termination and persistence of available source places have the same proof as before, with a place becoming unavailable when its outgoing step is selected. At termination the joint temporary lists have no extra ordinary edge outside marked components. In marked components they can have arbitrarily many additional edges. All provisional displacements are unmarked.

## 5. Covers and their cost

Write $D$ for the number of blocked owners minus the number of designations. As in [Section 6](fund.md#6-the-two-covers), write $p,g,w,l$ for the numbers of permanent steps, permanent free steps, waiting steps and provisional steps. Let $s$ count the permanent displacements in marked components. They all arose at ordinary targets. Let $N$ be the number of unmarked blocked active owners in live rows.

Write $k$ for the number of live rows and $m$ for the sum of matching numbers on the permanent lists **outside** marked components. In the marked components write $m_0$ and $m_1$ for the sums of matching numbers on the permanent lists and the joint temporary lists respectively. These induced subgraphs of four-cycles are bipartite, so their vertex-cover numbers equal their matching numbers.

Start from all bases and designated labels in both covers, with the two allowances per unblocked owner. As before the combined budget is $4q-2D$.

* **Base cover.** Omit the active allowances of all permanent, waiting and provisional displacements, saving $p-g+w+l$. Cover the ordinary contacts remaining on the joint temporary lists. The unmarked part costs at most $2m-k$ by the triangle-free bound in Section 6. The marked part costs $m_1$.
* **Spoke cover.** Retain every unblocked active purchase except for the $s$ marked permanent displacements. Buy the $k$ live spokes, the $N$ indicated unmarked active legs, and a vertex cover costing $m_0$ on the permanent marked lists. This pays all ordinary contacts. In particular every waiting and provisional displacement has its active purchase, even if it belongs to a marked component. Buy the $p$ permanent payments as in Section 6.

There are $N+(p-g-s)$ source places and $p+w$ have a permanent or waiting step. Thus there are $N-g-s-w$ available sources. Use the final bipartite vertex cover of size $l$ on the available sources and ordinary targets. Drop the available bases except for its left side and buy the remaining target legs on its right side.

We check the effects of the omitted active payments. No omitted marked active leg can be the **demanded** leg of a dropped source by Lemma 3. A marked blocked owner at a label of type A cannot cause a gap on an idle receiver since every idle owner there already has both its legs paid. At type D the tip with the sole blocked idle receiver has no blocked active owner. At that tip the only possible omission of an unblocked active purchase is a marked permanent displacement. Such a displacement is at an ordinary target, where the permanent payment buys the remaining leg. As proved in Section 4, all original demands on that receiver are on this very leg, even those whose other leg was active. All other owners at the tip are active, and a dropped demand reaching one of them has its own active purchase by Lemma 3 or by the retained unblocked payments. At undesignated labels every active payment persists. This proves that the previously ignored active other legs create no gap.

As in Section 6, only a waiting step $abT$ can leave an uncovered alternate $cbT$ at a blocked receiver $acT$. All active payments at its target tip persist. Let $E$ be the set of distinct opposite bases $cb$ for these uncovered alternates. If the same base is needed several times, include it once. Each member belongs to the graph $H$ of dropped bases. Put $r=|E|$, restore all bases in $E$ in the spoke cover, and set

$$
J=H-E.
$$

Each restored base pays all its waiting obligations. A triangle cover of $J$ finishes the spoke cover. Combining the costs gives

$$
\begin{aligned}
4q-2D
&-(p-g+w+l)+(2m-k)+m_1\\
&-s+k+N+m_0+p-(N-g-s-w)+l+r+\tau(J)\\
&=4q-2D+2g+2m+m_0+m_1+r+\tau(J).
\end{aligned}
$$

## 6. Two comparisons with the same head graph

The purpose of restoring all opposite bases is to leave the same graph $J$ available in two different packings. In the first we gain one triangle per distinct obligation base. In the second we can use the extra marked ordinary edges created by the waiting displacements.

Use the permanent comparison packing of [Section 7](fund.md#7-the-enlarged-head-graph-and-comparison), namely all designations, the undisturbed unblocked natives, the permanent alternates, and the ordinary matchings on the permanent lists. Its size is $q-D+g+m+m_0$.

For each $cb\in E$ choose one corresponding waiting step $abT$ with receiver $acT$ and insert the head triangle $abc$. The three bases are free. The receiver $ac$ is blocked and idle. The reserved source $ab$ was blocked or permanently displaced with no outgoing permanent step. The opposite $cb$ was dropped. These are three disjoint categories, and no base is repeated within any category. The restored bases in $E$ and the two reserved categories are disjoint from $J$. Add a maximum triangle packing of $J$. The rank of $F$ gives

$$
g+m+m_0+r+\nu(J)\le D.
$$

For the second comparison perform every waiting step as well, omitting its displaced native and adding the alternate. The net change in size is zero since all waiting steps are packed displacements. Their sources and targets are reserved, and none of their bases is in $J$. Use the matching on the enlarged marked lists. These lists are exactly the marked parts of the joint temporary lists since provisional displacements are all unmarked. The ordinary edges outside marked components have not changed. The exterior labels used by these ordinary contacts are distinct because there is just one list entry per tip. Again add a maximum packing of $J$. This gives

$$
g+m+m_1+\nu(J)\le D.
$$

Adding the two inequalities pays the entire term $m_0+m_1+r$ in the cover bound. This proves Theorem 1. $\square$

The theorem removes both strict expansion and the global distinct-label condition. It leaves the treatment of active vertices of degree one open, as well as the other hypotheses on the packing and its active legs. It does not prove unrestricted transfer or Tuza's conjecture.

## 7. Reproduction

Use Python 3.10 or later, assertions enabled. The [checker](degree.py) imports [shared.py](shared.py) for the local exchange checks and [fund.py](fund.py) for graph construction and the exact packing and covering routines, with the dependencies described there.

~~~sh
python3 -B degree.py | diff -u degree.txt -
~~~

An empty difference reproduces [the recorded results](degree.txt). The checker verifies the seven displayed local exchange variants, including free and packed incoming legs. It reconstructs the graphs from their native triangles, exterior labels and extra legs. It checks all three ranks, minimum degrees, the incidence conditions used for the payments, the marking rule, the actual covers and both comparison packings. The last rank calculation can take longer than the others.

At ranks 11 and 12 three and four incoming heads respectively give the new payment case of Lemma 2. In the rank-17 graph both matching pairs at the marked receiver have active legs. The rank-20 example sends a permanent displacement into a marked cycle. The rank-26 example sends a waiting step into such a cycle. There the permanent marked matching has size zero, while the second comparison gains one marked edge. The rank-31 example instead restores one opposite base in the first comparison. These checks illustrate the separate roles of the two bounds.

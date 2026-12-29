# Independent review of the common outgoing head argument

29 December 2026 UTC. Agent-assisted review of [the star argument](star.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). Reviewed draft SHA-256 before link and status edits `bedd3442d430a7de7c318f20012f2369bbed197828cf6bb47b6cbb1f686bb881`. No Lean or Rocq coverage.

**Verdict.** The proposition and its exceptional-star corollary pass. In particular the matching in the augmented graph can use an incoming vertex in the same row as a second required source. The proof correctly allows the loss of one original pair in that row. The [new common-head extension](common-head.md) was developed during this review and requires a separate check.

## Scope and inherited exchanges

Let $F$ be finite and simple with head set $U$, matching $M$ in $F-U$ and new vertex $x$ adjacent precisely to $U$. Fix $q$ edge-disjoint triangles of $F-M$ with two heads each under

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

Keep the single ordinary leg condition at each exposed owner and the paired-support exclusion of [the arrow argument](arrows.md). Keep the restriction of [the exceptional pair argument](matching.md) that the native tip of each exceptional head edge is exposed and adjacent to no other heads. The exceptional graph $J$ collects the edges $ac$ for which some arrows $a\to h,c\to h$ have witnesses on distinct ordinary labels. In computing $J$ count all ordinary contacts. In the exposed designation procedure use internal contacts only.

I checked the use of those hypotheses against [the rank exchanges](REVIEW.md#2-rank-exchanges) and [the local cover construction](../local/local.md). The ordinary request on $aT$ through an alternate $abT$ cannot be received by an exceptional owner $acT$. Its two head neighbors would force $b=c$, making $abT$ the original owner, contrary to being an alternate. Thus the exclusions on distinct witness labels at a receiving base still hold. At an unexposed owner the same exclusions hold by the required exposure of exceptional tips. A collision of an auxiliary spoke with the partner on the same side is excluded by paired supports. None of these arguments requires exceptional edges to be disjoint.

The subsequent label assignment prevents opposite requests because a single ordinary label cannot be assigned to two different heads. An internal contact between remaining legs of two blocked owners forces support on both. An unsupported target is therefore isolated before the list changes. At two unsupported tips a contact touching a blocked owner would have forced support at one of those tips. These facts justify the revised row graphs for **any** matching in $B$. For the matching size $p'$ actually used, the incoming legs that are not free displace $p'-g$ distinct unblocked owners, all at designated tips. Their omitted allowances do not interfere with the payments at unexposed tips. The entire spoke cover continues to use the original unblocked payments.

## Reconstructing the argument

1. **Where the center comes from.** A missed triangle consists of three dropped, supported, exposed bases with unique orientations. In a transitive orientation the two nonsinks have assigned witnesses into the sink on distinct labels, since their heads differ. Their common edge belongs to $J$. In a directed cycle the three partners lie outside the triangle. If their outside heads were all different, replacing the six owners by the three assigned contacts, the three partner spoke triangles and the head triangle would gain one in $(F-M)+xU$. Two partners must share an outside head, giving an exceptional edge between two tails. Neither argument uses uniqueness of the exceptional edge. If $J$ is a star, every missed triangle consequently has an outgoing edge at its center.
2. **Which sources can be freed.** Fix a maximum matching in $B$. From unmatched left vertices follow unmatched edges to the right and matched edges to the left. A reached right vertex is matched or there would be an augmenting path. Both ends of a matched edge have the same reachability. Every neighbor of a reached left vertex is reached. The unreached left and reached right vertices form the original minimum cover. A required dropped source is reached. Flipping an alternating path from a free left vertex to it preserves size and leaves that source free. One such operation per distinct row is simultaneous because each edge of $B$ stays in its row.
3. **Changing the center.** In the link of $a$ take a maximal matching of size $u$ on the outgoing vertices. Restoring its $2u$ incident bases at $a$ covers all edges within that set of outgoing vertices by maximality. The uncovered edges now each join one outgoing and one incoming vertex. Delete the $2u$ corresponding reached left vertices from the reached part of row $a$. Each remaining link edge uses the old left vertex for its outgoing end and a new right vertex indexed by its incoming end. A minimum cover of this augmented graph pays for all remaining link edges. Any old edge outside that graph has either an unreached paid left endpoint or a left endpoint whose base was restored. Thus replacing the old $b_0$ reached right payments with $b_1$ payments is valid, even when it releases some old targets.
4. **Paying for a second source in a row.** A maximum augmented matching selects $v$ link edges and $b_1-v$ old pairs. The new link edges are disjoint from all $2u$ earlier endpoints. Every center source of the $t=u+v$ selected triangles is deleted or used by a new matching edge. Each of the first $u$ triangles has one further source, and each of the last $v$ needs its incoming source at $a$ freed in a peripheral row. These $u+v$ rows are distinct. Expose the sources by step 2. The remaining peripheral edge in each of the last $v$ triangles may use that same row again. Discard its matched pair if necessary, losing at most $v$ pairs. This gives $p'\ge p-b_0+b_1-2v$ without changing any cover.
5. **Checking the two budgets.** The $t$ selected head triangles have pairwise disjoint edges because their link edges form a matching. Their bases are blocked and none belongs to the $p'$ comparison pairs. The remaining comparison contacts use no head edges. With $D$ the excess of blocked owners over designations, $m'$ the sum of the revised matching sizes and $g$ computed for the new matching, the comparison packing has $q-D+g+m'+t$ triangles in $F$. Thus $m'+g+t\le D$. Write $r$ for unexposed misses and $k$ for live rows. The bounds are

$$
C_{\mathrm{spoke}}\le2q-D+r+k+p+2u+b_1-b_0,
$$

$$
C_{\mathrm{base}}\le 2q-D-r-(p'-g)+2m'-k.
$$

The sum is at most $4q-g+(p-p')+2u+b_1-b_0-2t\le4q-g$. This proves $\tau(F+xU)\le2q$. The terms $m',g$ must be taken from the final comparison matching. There is no assumption that an old displacement survives a change of matching.

The proof applies to vertex-disjoint groups of missed triangles with their own common outgoing heads. All touched rows are heads of their groups, so comparison matchings and costs can be combined. For an empty family of missed triangles the original two-cover argument already suffices.

## Exact examples and reproduction

Use Python 3.10 or later with assertions enabled and only the standard library. From this directory run

~~~sh
python3 -B check.py | diff -u check.txt -
~~~

Expect an empty difference. I ran [the checker](check.py) under Python 3.13.5 and recorded [the output](check.txt). It reconstructs all triangles from graph edges. For packing it branches on a shared edge, either skipping all its triangles or taking exactly one of them and deleting all conflicts. A triangle with at most one conflict can always be taken by exchanging its sole competitor if necessary. The recursion memoizes sets of remaining triangles. The checker also reconstructs the designation sequence, bipartite graph, original and augmented matching and cover certificates, comparison packing, and both actual covers.

Use exactly the following native triangles, ordinary labels and matching labels. Lowercase letters are heads, uppercase letters are exterior tips. The graph has no other edges.

~~~text
native      abA adB acC bdD cdE buF cuG aeH dgJ egK
ordinary    AF DF CG EG BH JK
matching    AC BD EJ FG HK
~~~

The five matching contacts are hard and initially eligible. Each owner has a unique active leg and each ordinary label has a single contact. All ten bases drop. The missed triangles are $abd,acd$ with arrows $b\to a,c\to a,a\to d,b\to d,c\to d$. The two exceptional edges are $ab,ac$. The old $B$ is empty. In row $a$, the new left-to-right edges from $ad$ to $b,c$ have matching size one. Retaining $ad$ repairs both misses. A comparison packing of ten consists of the five matching contacts, $aBH,bAF,cCG,gJK$ and $abd$.

For the second graph add precisely

~~~text
native      akP dfP etP ikQ ijR bhL alL dmL hnM noN cpT aqT drT psU svV
ordinary    QR MN UV
matching    PQ RS LM NO TU VW
~~~

The core designations request $aP,bL,cT$, permitting the further designations $kPQ,hLM,pTU$. All other added matching labels have no contact. The same two head triangles are missed, and $J$ remains the two-edge star. Row $a$ has one target $P$ adjacent to $ad,ae$. Row $b$ has target $L$ adjacent to $ab,bd$. Row $c$ has target $T$ adjacent to $ac,cd$. All three right vertices are reached. Initially match $ad$ to $P$, $ab$ to $L$ and $ac$ to $T$. In the augmented center row match $ad$ to new vertex $b$ and $ae$ to $P$, with minimum cover $\lbrace ad,P\rbrace$. For the comparison packing with $abd$ the entire pair in row $b$ must be lost, since both its sources occur in the triangle. Retain $ae$ to $P$ and $ac$ to $T$. This realizes $p=3$, $b_0=1$, $b_1=2$, $v=1$, $p'=2$ and $c=1$. The inequality $c+p-p'\le2t$ is tight here.

| Owners | $\nu(F)$ | $\nu(F-M)$ | $\nu((F-M)+xU)$ | $\nu(F+xU)$ | Initial cost | Repaired cost | Base cost |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 10 | 10 | 10 | 13 | 19 | 20 | 19 |
| 25 | 25 | 25 | 25 | 30 | 45 | 46 | 40 |

The second graph also tests a step of [the proposed extension](common-head.md) by using $d$ as center. Both link edges point to $a$, and each tail has just one target. The request at $aL$ uses an unblocked idle owner. Restoring the row of $a$ to all bases, paying $aB$ for its original contact and removing the idle payment $aL$ gives a cover of size 43. The checker verifies this cover directly.

To force the common center to be a sink, identify only the vertex $d$ of two otherwise disjoint copies of the second graph. Every triangle of the original graph lies in one copy. With the spokes added, triangles still belong to a single copy since there are no cross edges. Hence the three required upper ranks are at most the sums of the corresponding ranks, even though the spoke $xd$ is shared. The native packings attain all three sums. No new exceptional edge appears, since different copies have no adjacency away from $d$. No dropped base has tail $d$. All four missed triangles contain $d$ and have no other common head. This construction illustrates the scope difference. These examples establish no general conjecture.

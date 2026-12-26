# Independent review of the pair budget and label arguments

25 December 2026. Agent-assisted, nonblind mathematical review. **Pass for the partial claims with the hypotheses below.** No Lean or Rocq verification. I worked from the submitted drafts and the cited repository revision. I developed the separate bipartite extensions after checking the original claims. This review does not certify those extensions.

## Scope and dependencies

I compared the statements with the triangle hypergraph in [Tuza, Example 1, p. 706](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers50.pdf#page=2), the [1990 source](https://doi.org/10.1007/BF01787705) as described in the [eligibility record](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/eligibility.md), and the definitions on research at `64f5f7f99b152c7ff93c4c0a54852a640e7dfd79`. The packing consists of edge-disjoint triangles, and a cover is an edge set meeting every triangle. The desired inequality is $\tau(G)\le2\nu(G)$ for every finite simple graph. None of the results here removes all restrictions on a maximum packing.

I checked the uses of the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md), the [tip lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/path.md), the [first pair exchange](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md#first-exchange), and [localization](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/labels/localization/localization.md). The decomposition uses a maximum packing. No tightness, minimal-counterexample or sealed-edge assumption is needed. The residual graph omits the edges of **all** exceptional owners. Every triangle with two edges of one owner is that owner. After paying the other $m$ exceptional owners in full, the remaining kinds are precisely triangles in the residual, chosen owners, their pages, pair demands and three-owner demands. The pages at a chosen type 3 owner have the common tip, so one opposite pair suffices there.

## Pair budget

The no-pair proof [checkpoint.md](checkpoint.md) and the simultaneous [pair-budget.md](pair-budget.md) both pass. The latter gives the stronger no-pair saving $11r/234$. In general the conclusion is

$$
\tau(G)-2k-m\le(11/13)(P-r/18).
$$

The marks may be any fixed retained subset satisfying the stated hitting conditions, chosen before sampling. In particular a fixed set of marked positions meeting all demands can be supplemented by one packed-spoke position at every unrepresented owner. Such a position exists since three unused spokes would put the owner in a unit.

I checked independence inside one packed unit face even when pair demands occur. Each owner contributes at most once there. If two contributing owners shared an exterior vertex, their vertices on the face would differ by edge-disjointness. Distinct tips would give a residual triangle through a packed edge of the face with a vertex outside its unique unit. Equal tips yield a pair demand with those same tips, ruled out by the first exchange. This also handles opposite orientations or repeated use of one packed spoke. Given the face bits, the two exterior bits needed for each request are disjoint from those for every other request. Each request has constant probability $1/4$ under this conditioning. No assertion of independence between faces is needed.

A charge is for two **distinct** requested edges in the same packed face. One extra edge at a charged face suffices, including the five-clique case with a request in its other face. The independent check below also tests all possible unit request sets. A missed pair demand requires both chosen edges to cross, with probability $1/4$. For any fixed set of covering chosen positions we can pay just its crossing ones. Alternatively we can pay just the equal-bit connectors. These give the three displayed bounds on $P$ by linearity without independence between demands.

With $D=\tau-2k-m$, the all-retained rule and the cut rule respectively cost at most $h-2r+\sum A_F$ and $(r-h)/4+P+\sum C_F$ above the baseline. When weighting the former by $2/11$, the coefficient of $h$ after the joint charge estimate is $2/11-1/4+3/44=0$, and that of $r$ is $-4/11+1/4+23/396=-1/18$. In particular when $m=0$, each of $L\le2r/9$ and $v\le r/9$ suffices separately. There is no unconditional estimate here forcing either condition.

## Independent exact calculations

Use Python 3.10 or later with its standard library and assertions enabled. I ran these commands with Python 3.13.5 in the draft directory.

```sh
python3 -B fee.py | diff -u fee.log -
python3 -B joint.py | diff -u joint.log -
python3 -B pair-audit.py
python3 -B pair-obstruction.py
```

Both comparisons gave no differences. My [independent check](pair-audit.py) enumerates all unit packings and all subsets of their packed edges as requests, then looks for an edge subset meeting every triangle and the requests within budget. It found a valid cover for 32 four-clique and 960 five-clique cases. For the probabilistic estimates it counts outcomes in eight bins indexed by subsets of the three packed edges. Each new mark multiplies each bin by the number of nonrequest outcomes and adds its former mass to the bin with the requested edge inserted. This avoids the submitted inclusion-exclusion formula. It also keeps all edge orders. The 679 nonempty ordered triples through size 14 give maximum cut charge per mark $80771/1179648$ at $(3,3,3)$. All $\binom{22}{9}-1=497419$ nonempty ordered arrays through size 13 pass the simultaneous inequality. Minimum slack divided by $W$ is $19/22176$, with one mark per edge and owner degrees $1,1,3$. Beyond these ranges the stated unit upper bounds follow directly from the charge probabilities being at most one.

## Three colors and auxiliary positions

The [label argument](labels.md) passes. Each representative at one four-clique uses a different packed edge, so the bipartite multigraph has maximum degree three. Its three matching colors exist by regularization and Hall's theorem. Every matched representative position is already among the designated purchases and is counted once. In a five-clique the unused four-cycle admits the prescribed protection of two disjoint edges. Any two incident edges include a protected edge. For protected labels, every matched representative supplies another copy of an edge already purchased at a five-clique. For unprotected labels, $t>0$ matched groups give $t-1$ savings. These are separate savings across labels even if several five-cliques buy the same protected edge. With singleton groups the sum of omissions and duplicate savings is at least the number of positions. For one double and one singleton it is at least five in the three colors together, as required. Here that label must be outside all five-cliques by hypothesis.

The [third-case argument](third-case.md) and [local orders](local-order.md) also pass. A position $p=v_jv_k$ and its auxiliary $q=v_kx_j$ determine the shared endpoint, and hence the only other edge of the auxiliary owner through it. This determines the demand. An outgoing arrow is consequently associated with just one omission constraint for its tail and that target. A sink among unmatched positions, if omitted, has all its auxiliary targets matched in that color. Two omissions in one third-case demand would then match two positions of the same auxiliary owner. In the exceptional size-two equal-color situation a single chosen omission has one potential conflict and two choices of color, so the successive choices work.

I checked [the reciprocal-arrow exclusion](two-cycle.md) both from the proposed exchange and in the written proof. The shared label of the distinct units packing $bt,du$ excludes $tu$ in the residual graph. Hence the units at $su,st$ differ, and their opposite labels are different. The endpoints of these labels cannot be adjacent to $a,b$ in the residual. To make the exclusion of $a,b$ from $A,B$ explicit, note also that $f,g$ cannot equal $a,b$ by disjointness of packed edges, and $v=b$ or $w=a$ would put $ab$ in the residual. No unit through $a,b$ can share an edge with $A,B$, since the only remaining candidate in either is its own packed edge. The outside-vertex observation forces $A\ne B$. If those units share an edge, it cannot be opposite both required edges, so one change avoids it. The two pairs at $a,b$ are independent and the five replacement triangles are edge-disjoint. This works even if $f=g$ or $v=w$.

The size-three corollary passes. A directed cycle on three positions must be a directed triangle with outdegree one everywhere. If two or more colors occur, omitting one available sink in each used color suffices after counting duplicates. With only one matching color, a single omitted position has at most one conflict and two possible omission colors. In [local-order.md](local-order.md) the warning about a possible two-cycle is superseded by this exclusion. Cross-link the statements if both are retained.

## Boundary of the argument

My [stress test](pair-obstruction.py) uses four-cliques $xtpq,yspq,xabt,xcdt,yaes,ycfs$ and adds $be,df$. Pack $xtp,ysp,xab,xcd,yae,ycf$. Enumerating cliques and triangle families confirms precisely the first two units and four exceptional type 3 owners. The only demands are $abe,cdf$. Exact branching on including a triangle for packing and on a covering edge for a chosen triangle gives $\nu=6$, $\tau=7$. The common label $pq$ has two groups of size two. The direct extension of the three-color estimate would require savings of eight, but its formula gives five when the two representatives have the same color and six otherwise. This refutes that unrestricted local estimate only. The graph satisfies the stated pair budget as an inequality and satisfies Tuza's inequality. It lies outside the multiplicity conditions of the three-color proof.

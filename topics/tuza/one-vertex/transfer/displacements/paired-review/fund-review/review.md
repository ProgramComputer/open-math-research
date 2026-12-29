# Review of the two allowances for idle owners

29 December 2026 UTC. Independent agent-assisted mathematical and computational review for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). The [input digests](inputs.sha256) identify the files reviewed. The later removal of the distinct-label support assumption has a [separate review](shared-review.md).

**Verdict.** Theorem 1 of [fund.md](../../fund.md) passes under its stated hypotheses. The amended sufficient example in Section 1 is correct. I checked the use of [the crown classification](../../core.md#6-what-the-reduced-rows-rule-out), the label decisions, simultaneous promotions, both covers, the construction of $J$ and the packing comparison. No Lean or Rocq verification.

## Scope against the source

The [stronger matching transfer in TUZA-29](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L17) asks whether $\tau(F+xU)\le 2\nu(F)$ when $M$ is a matching outside the heads $U$, $\nu(F-M)=\nu(F)$ and every head edge is compulsory in $F-M$. Here packing means edge-disjoint triangles, and covering means meeting triangles by edges.

The theorem requires a fixed packing of $q$ two-head triangles in $F-M$ and equality of the three ranks of $F,F-M,K=(F-M)+xU$ to $q$. Any maximum packing of $F-M$ omitting a head edge could be augmented through $x$. This implies the compulsory-edge condition and makes every head edge a distinct native base. The packing leaves every exterior edge unused, so an exterior triangle or an entirely free contact would augment in $F$. An ordinary contact with just one packed leg gives a gain in $K$ by moving its owner through $x$ on the same base. Thus both ordinary legs are packed.

Further restrictions are at most one active leg per owner, counting all ordinary contacts, and a support on the full active rows with distinct exterior labels and strict independent-set expansion. These hypotheses do not require independent active heads or a triangle-free head graph. Adding matching edges to fresh exterior leaves creates no triangles and does not change ordinary activity.

The conclusion is the reduction

$$
2\tau(F+xU)\le 4q+\tau(J)-2\nu(J),\qquad J\subseteq F[U].
$$

In a nontrivial edge-minimal counterexample application, the head graph is smaller, so $\tau(J)\le2\nu(J)$ gives the desired transfer bound. For $q=0$ there are no head edges or old triangles. No unconditional bound on the defect of an arbitrary $J$ follows from this comparison. The unrestricted matching transfer and Tuza's conjecture remain open.

## 1. Demands from the fixed support

I checked the dependence on the [rank exchanges](../../../heads/REVIEW.md#2-rank-exchanges) and the [earlier review](../core-review/review.md). The proof does not require a support vertex to be the sole active leg at its tip. It must be the sole active leg **of its owner**. Every active leg is in the support vertex set and has degree at least two. Within one row, distinct vertices have distinct outside heads since the native bases are distinct. A triangle in any row would give an exterior triangle.

For an alternate $abT$ from $abR$, an ordinary support neighbor at $ahS$ cannot have $S=T$, since $bRS$ would activate $bR$ also. At most one partner $h$ can make $bhT$ native. With a clean partner we may use $aRS,abT,xah$ in place of $abR,ahS$ and move any owner of $bT$ to its spoke triangle if $aT$ were free. Cleanness ensures disjoint spokes. This proves packedness.

If $acT$ receives the demand and $cTV$ with partner $cdV$ is ordinary, then $d=b$ would activate both legs of $cdV$. For any clean partner $h\ne d$, remove $abR,ahS,acT,cdV$ and insert $aRS,xah,abT,cTV,xcd$. The two labels are distinct since the first avoids $T$. A further owner of $bT$ can move through $x$ unless it is $bdT$, in which case $dTV$ activates the second leg at $cdV$. Hence every clean partner must equal $d$. A second support neighbor must then be dirty, with base $aj$ and native $bjT$. Its own other neighbor is clean for $ajT$ because $jT$ already belongs to $bjT$. That neighbor must again have base $ad$, making a triangle in the support row. This proves the opposite-leg exclusion.

For demands on both legs of $acT$ the receiver is therefore idle. The two families of clean incident support edges in the crown proof use distinct witness labels across rows by the support hypothesis. The disjoint-edge exchange gives cross-intersection. If a family has a common vertex, any other incoming head needs both a clean edge to the center and a dirty neighbor which also has a clean edge to the center. That would make a triangle. The opposite family must then also meet the center because two nonincoming neighbors cannot form a demand. Otherwise disjoint pairs in both families force the same four outside vertices. Every support neighbor of an incoming head lies there. Three or more incoming vertices force a four-cycle, with an independent opposite pair of incoming vertices having only two neighbors. Strict expansion excludes this. Two disjoint edges require at least two incoming vertices, leaving the two paired paths of the crown theorem.

The final exchanges proving packedness of the two incoming legs and inactivity of the opposite legs at distinct owners use two support edges from different rows. Their labels are distinct and avoid $T$. The possible third contact uses $T$, so it cannot repeat either label. These are the remaining uses of the support's label condition. The step construction below uses all ordinary edges, including edges left out of the support. The [earlier orientation test](../../route.md) is not an extra hypothesis.

## 2. Matching labels and idle purchases

One designation per matching label blocks at most one owner at each endpoint. A hard contact uses only inactive legs. A blocked active owner consequently keeps its active leg. Labels have disjoint endpoints, so their idle allowances cannot overlap.

* In A both idle legs can be bought for every idle owner at the tips. A designated contact without idle owners blocks at least one active owner. In B every contact on the label already has an active purchase. Neither case can create a step target.
* In C the label in both covers costs two. If a two-head receiver has both incoming legs paid, its own two legs may be omitted. Those incoming legs are at other owners, and all other idle receivers still have both their own legs. If there is no such receiver, the two-head case has a single active incoming owner and a single unpaid incoming leg. In every remaining case one payment per idle owner suffices. This costs at most $s\le2s-2$ for $s\ge2$. No displacement can cancel one of these active purchases.
* In D any active incoming leg at the idle tip is on an unblocked active owner. It remains paid in the spoke cover even after a displacement. Distinct incoming owners in the two-head case would have their opposite legs inactive, so both incoming legs must be active since there is only one idle owner. A common incoming owner has one active leg. Deleting paid incoming legs therefore leaves at most one common head if both target legs still need payment. In the single-sided case a hard contact on the other leg permits the indicated designation. Otherwise the one demanded leg pays all hard contacts. When nothing remains, two label purchases suffice.

At termination a deferred undesignated label can require a leg $aT$ from an available source only when no hard contact uses $cT$. Requiring both would exclude every hard contact, whereas D has at least one. Its two purchases suffice even before deciding which available bases to retain.

## 3. Promotions and the two covers

Each step removes an idle target entry, incident to no ordinary edge. It either deletes this entry permanently or replaces it with the active leg of a different, unblocked owner at that tip. The second leg used in the alternate is inactive and differs from both target legs by base uniqueness. Distinct targets give distinct displaced owners. The matching on exterior labels prevents a future designation from revisiting a newly occupied tip.

A new ordinary edge with two temporary ends persists because **both** steps are promoted in that round. A new edge with one temporary end persists for the same reason at that end. Old edges are never lost. Hence live rows and permanent source places persist, and every permanent displacement has a live row. Only one deferred designation is processed at a time, reserving its source before processing the next. A further round either fixes a new designation, makes a new step permanent or terminates. At termination every waiting or provisional displacement has a nonfree incoming leg and an isolated joint list entry.

Let $D$ equal the blocked count minus the designation count. Initial cost for both covers is bounded by $4q-2D$ after allotting two purchases per unblocked owner. Write $p,g,w,l,k,m,N$ as in Section 6 of the proof.

1. The base cover omits the active payment for $p-g+w+l$ distinct unblocked owners. Their matching labels are already bought. Any remaining ordinary contact has both legs in the joint lists, where the temporary additions are isolated. In each nonempty permanent row a maximum matching's endpoints cover every edge. One end of a chosen matched edge has no unmatched neighbor, since otherwise the matching augments or the row has a triangle. The row cost is at most $2m-k$.
2. The spoke cover keeps displaced active payments and buys $k$ spokes, $N$ blocked active legs in live rows, and one payment for each permanent target. If two blocked active endpoints are adjacent, they make their row live. Every other ordinary contact has an unblocked purchase. The $N+p-g$ source places are distinct. Removing the $p+w$ reserved ones leaves $N-g-w$ available, including provisional sources. A minimum vertex cover of the final bipartite graph costs $l$. Each left choice retains a base and each right choice buys a remaining leg. Therefore every ordinary target demand from a dropped base is paid. If a dropped alternate reaches an active receiver its demanded leg is active by the opposite-leg exclusion and belongs to the source's live row. All remaining idle cases were paid above except a possible opposite obligation per waiting step.

## 4. The head graph and packing

A waiting step on $ab$ toward $acT$ keeps $ab$. If $cbT$ is missed, $cb$ must be dropped. Add $ab,ac$ to the dropped graph. Across waiting obligations these added edges are distinct since sources are distinct active owners and targets are distinct idle owners. The **dropped** edges $cb$ need not be distinct. A minimum triangle cover of $J$ hits the triangle $abc$ for every obligation. A chosen dropped edge is restored. A chosen extra edge buys $bT$ for its own obligation. No extra edge is needed for an uncovered all-dropped head triangle because its three edges lie in the original dropped graph.

In the comparison packing, each permanent step uses a base released by blocking or permanent displacement. Its target legs avoid all designation legs and listed remaining legs. Keeping all unblocked owners except the $p-g$ permanently displaced ones gives $q-D+g$ triangles after adding designations and permanent steps. One entry per tip makes the $m$ ordinary matching labels distinct across rows. Every edge of $J$ is still free because no available or waiting base supplies a permanent step, and the added idle bases were blocked. Hence $g+m+\nu(J)\le D$.

Adding the two costs gives

$$
4q-2D-(p-g+w+l)+(2m-k)+k+N+p-(N-g-w)+l+\tau(J)
=4q-2D+2g+2m+\tau(J).
$$

The comparison now proves the claimed inequality.

## 5. Tests and clarification

The [author's checker](../../fund.py) reproduces [all thirteen records](../../fund.txt). I also constructed five two-target graphs in [check.py](check.py). The code imports only the rank routine from the [earlier independent audit](../audit.py). It reconstructs each graph and determines the three ranks by branching on triangles sharing an edge. It checks every support condition, the alternate and hard-contact sets, permanent and temporary row edges, both covers against every triangle, and the packing with the head correction.

For each of the first five lines of [check.txt](check.txt), the numbers give $q,D,k,m$, the base and spoke cover sizes, the comparison size before adding head triangles and the number of head triangles in $J$.

* At ranks 57, 47 and 37 the only new ordinary edge joins two temporarily displaced entries. The two steps are respectively waiting with waiting, waiting with provisional, and provisional with provisional. In each case both promote.
* At rank 56 that edge is on a label shared with a second row. Neither contact belongs to the support. The full ordinary row still forces both promotions.
* At rank 52 two isolated waiting displacements leave two opposite obligations on the **same** dropped base $cs$. The graph $J$ has two triangles sharing $cs$, so its packing and cover numbers are both one. The two covers cost 100 and 105 against $4q=208$.

The original sufficient example needed a qualification. Two edge-disjoint odd cycles may overlap in a row. In the pentagons $U-X-V-Z-Y-U$ and $U-P-V-Q-R-U$, the independent set $\lbrace X,Y,P,R\rbrace$ has just the four neighbors $\lbrace U,V,Z,Q\rbrace$. One row with distinct private columns realizes this example with all ranks eight. A vertex-disjoint spanning family within each row does give strict expansion by summing over cycles. The reviewed revision of Section 1 now includes this qualification. The last line of the test output concerns [the shared-label proof](shared-review.md).

## Reproduction

Use Python 3.10 or later with assertions enabled, the sibling audit and the source files listed in the [digest record](inputs.sha256). I used Python 3.13.5. Run from this directory. Expect matching digests and no output from the comparisons.

~~~sh
shasum -a 256 -c inputs.sha256
python3 -B ../../fund.py | diff -u ../../fund.txt -
python3 -B check.py | diff -u check.txt -
~~~

**Integration note.** The coordinator adapted the paths for the research branch, standardized Markdown and regenerated the input digests for these files. The source question is linked at its original repository. The shared-label result now explicitly imposes the qualification from its review.

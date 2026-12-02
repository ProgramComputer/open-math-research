# Independent review of the adaptive four-cycle reduction

**Verdict: accepted for the stated local scope.** The independent replay
constructs and checks all 2,837,760 local positive recipes, verifies both the
frozen and independently searched domination witnesses, and accepts the
explicit adaptive covering certificate. No gap was found in the ambient join.
This is an agent-assisted, non-blind review. **Lean or Rocq verification: none.**

The reviewed block is the induced graph $K_7$ missing the cycle
$34,45,56,36$. Its three universal vertices are $0,1,2$; its four tips are
$3,4,5,6$. The claim is a local reduction, not irreducibility of any particular
graph and not a full proof of Tuza's conjecture.

## Exact scope and domain prerequisite

It suffices that each of the three centers has degree at most eleven and every
edge incident with one of them lies in at most five triangles. The argument
needs no degree or codegree bound at an unrelated edge. Center spokes in at
most one triangle admit the standard immediate edge reduction; otherwise the
numerical domain below applies.

Each center has six neighbors in the block, hence at most five exterior
neighbors. The centers' exterior sets $W_0,W_1,W_2$ are disjoint: each
center--center edge already has five block common neighbors. A center--tip edge
has three common neighbors in the block, so the tip has at most two exterior
parents at that center. An exterior spoke has codegree exactly its degree in
$D_i=G[W_i]$ plus its number of tip contacts. It is between two and five, or
zero at an unused padded position.

The separate [site review](../review-sites/README.md) independently enumerates
42,684 types and directly checks 31,599 positive singleton removals. This
review takes that completeness result as a named prerequisite. It compares
the exact 11,085 retained keys with the keys of the frozen domination list;
it does not infer completeness from their count. The default replay needs
only that review's compact `retained-sites.json` and the parent certificate
files. It does not use the producer's optimizer or any scratch price table.

## Expanded local construction

Fix a core packing and selection. Let $F$ be the tips whose spokes to the
current center $i$ are free, and $B$ the tips whose spokes are unselected.
First choose a set $T$ of triangles $bpq$ where $p,q$ are the two parents of
tip $b$ and $pq$ is a private edge. Their private base edges must be distinct.
Triangles at different tips may share vertices. Select all three edges of
every chosen triangle. They cost $+1$ each in $|X|-2|S|$, use no center spoke
and use no core edge. Delete their private base edges from the residual
private graph and their two contacts from the parent set at that specific tip.
Other tips' contacts at the same parents remain.

In the residual data choose a matching of tips in $F$ to parents and pack its
contact triangles $ibp$, selecting each edge $bp$. Write $U$ for the used
parents. Matching distinct tips and parents prevents reuse of either center
spoke. For every tip in $B$, require all its residual parents except the one
chosen specifically at that tip. Let $R$ be their union. In particular, a
matched tip with two parents can still require its other parent, and a parent
already in $U$ can still belong to $R$ because of another contact.

For a full exterior star, pack private triangles $A$, use a residual private
matching $M$ avoiding $U$, and select a cover $V\supseteq R$ of the private
edges outside these packings. Select every packed private edge and every
matching base. The local deficit is

$$
|T|-|U|+|A|+|V|-|M|.
$$

For an unmarked exterior star, select the spokes to $U\cup R$ and use a
matching $M$ in the residual private graph induced by $R\setminus U$. Its
deficit is

$$
|T|-|U|+|U\cup R|-|M|.
$$

The [independent oracle](local.cpp) chooses covers before private triangles,
branches on the first uncovered edge, enumerates all residual matchings, and
tests the tip--parent choices. Every winning augmented recipe is expanded in
the **original** site graph. The added triangles restore their deleted contact
and private edges explicitly. The checker verifies packing disjointness,
coverage of every triangle touching a marked edge, selection of every spent
unmarked edge, and the literal integer deficit. It also rejects selection of
a spoke to an unused padded position. Soundness uses positive recipes rather
than a claimed optimizer minimum.

The replay checks 11,085 sites times 256 states. Of the 2,837,760 recipes,
2,835,387 mark the exterior star and 2,373 leave it unmarked. There are 176,049
winning recipes using the new tip--two-parent triangles. An optional complete
comparison also found exact equality with every producer price, not merely a
valid upper bound.

## Monotone transfer to the finite profile cover

The missing cycle has eight tip automorphisms. The verifier derives them from
the definition rather than importing a permutation table. Every retained site
and every orientation gives a vector indexed by the same 256 boundary states.
It reconstructs the 14,643 designated envelope vectors from their literal site
and orientation identities. No assertion that they form an antichain is needed.

The [domination checker](domination.cpp) directly verifies all 88,680 frozen
dominating indices, in every coordinate. It also independently searches for a
dominating row for every input vector using bitset intersections, and checks
the found witness literally. The two paths each verify 22,702,080 coordinate
inequalities. There are 70,794 distinct oriented vectors. If an envelope vector
dominates an actual vector, any core certificate valid with the envelope's
costs is valid using the actual site's positive recipes.

The [tree checker](tree.py) validates the 1,181 explicit core mask pairs by
decomposing their spent edges into edge-disjoint triangles, checking every
core triangle, and requiring selection of every spent tip--tip edge. It
reconstructs their boundary keys and core deficits itself. Its 3,583 groups
are literal nonempty restrictions of earlier groups by one coordinate value.

At a leaf, the selected core deficit plus the three coordinate maxima is
nonpositive. At a split, the same template covers every coordinate-value cell
where its deficit is nonpositive. Every remaining cell must have an explicitly
certified child with smaller volume. The checker verifies that the cells
partition the entire parent box; no failure-volume estimate or search
heuristic is used. It also checks that every recorded decision is reachable
from the root.

Center-factor sorting is sound: all six permutations of the three universal
centers preserve the marked block and its tip labels. A certificate for a
permuted box transfers by relabeling the core roles. This does not assume an
automorphism of the ambient graph. The finite certificate has 3,347 decisions,
2,063 direct leaves and 1,284 splits, at depth thirteen. It delegates 3,346
positive cells and immediately covers 4,020 nonpositive cells. The root covers
all

$$
14643^3=3139714705707
$$

ordered envelope triples. No joint realizability restriction on those triples
is needed, so this also covers every ambient-compatible triple. Each chosen
certificate has an integer deficit at most zero; this proof does not use the
earlier strict-average shortcut.

## Universal ambient join

Mark all block edges incident with a center. At each full-star site also mark
its actual exterior spokes; at an unmarked-star site mark none of those spokes.
Every new triangle $bpq$ has only unmarked edges, all selected. Its private
base is removed before further private packing, and its two tip contacts are
removed before contact packing. Hence it cannot collide with either. Core
packed edges are entirely inside the block. Across distinct sites, the
exterior sets are disjoint, so the new triangles cannot share an edge even
when they share a tip. All other disjointness follows from the free-spoke and
matching conditions checked locally.

A triangle on a marked center--center edge lies in the block. One on a marked
center--tip edge either lies in the block or uses an enumerated parent. On a
marked exterior spoke, the remaining cases use an enumerated tip contact or
an edge of the original private graph. The base edges removed for the new
triangles are selected, so those cases remain covered. The residual cases are
covered by the full-star recipe. Edges between different exterior sets cannot
complete a triangle through a center. Every spent edge outside the marked set
is selected, including all new tip--parent and private-base edges. Unrelated
ambient edges are therefore harmless. Neither a tip's exterior star nor an
unrelated edge is implicitly marked.

The combined $S,X,F$ satisfy the reduction framework with $|X|\leq2|S|$.
The marked set contains center--center edges, so the reduction is nonempty.
The tree chooses one actual core packing and its local recipes after seeing
the sites; it does not combine incompatible packings fractionally.

## Replay and regression

The domain prerequisite and this review have separate commands:

```sh
python3 ../review-sites/check.py
python3 check.py
```

The second command uses Python 3.10 or later and C++20, is offline, compiles
only in a temporary directory, and makes no persistent writes. It regenerates
the complete price vectors with the independent oracle. `--output PATH`
explicitly saves a report; `--compare-table PATH` additionally checks an
optional externally generated table. There are no scratch-only default inputs
and no raw price or recipe tables are stored in this review.

An optional [regression replay](regression.py) is independent of the large
certificate:

```sh
python3 regression.py
```

It exhausts the 5,036,522 old core packing/cover pairs on site
`(127;5,6,24,24)`, checks all relative tip orientations, and compares the
augmented method. It also checks a 22-vertex completion with maximum degree
eleven and codegrees two through five. That completion has a separate explicit
singleton reduction at tip 3, so it is only a regression for the former method.
The old best uniform average is $8/8$; the augmented one is $4/8$. All 64
relative triples pass after adding the new move.

[results.json](results.json) records the exact replay and hashes;
[sha256.json](sha256.json) records final package/input hashes. This review
depends on the separate domain/singleton review, shares the standard Python
and C++ toolchains, and is not blind. It does not independently discover the
covering tree and makes no claim of priority or proof-assistant verification.

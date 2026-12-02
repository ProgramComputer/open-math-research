# Independent review of the seven-vertex global transfer

**Verdict: pass, 2026-12-02.** The initial packing/cover, all ambient joins,
the full/partial alternatives, cyclic averaging argument and elementary
three-role inequality are sound.
This is an agent-assisted, non-blind mathematical and computational review.
**Formal verification: ⬜ None.** No Lean or Rocq coverage or priority claim is
made.

The [parent proof](../README.md) treats an induced $K_7$ missing two disjoint
edges. This review checks the global transfer and gives a separate
[accepted analytic verdict](analytic-verdict.md) on its elementary local
inequality and exceptional reduction. The independent
[review-sites](../review-sites/README.md) checks the older bounded numerical
domain. Those 1295 numerical exercises are additional checks, and are not
claimed to cover the stronger paper theorem’s whole domain.

## Exact hypotheses and saturated edges

Label the three singleton centers $0,1,2$ and the tips $3,4,5,6$, with exactly
the missing edges $34,56$ inside the induced block $J$. The transfer uses only:

- degree at most eleven at the three centers;
- triangle codegree at most five for each of the fifteen center-incident
  block edges.

No upper triangle-codegree restriction on center–exterior spokes is needed,
and there is no restriction on unrelated exterior degrees or triangle counts. Thus the root-local theorem in the parent README
is justified; the usual global degree/book bounds are sufficient.

Each center–center edge has five common neighbors already in $J$. Therefore
the exterior neighbor sets $W_0,W_1,W_2$ are disjoint: any shared exterior
neighbor would give a sixth triangle on that edge. Each center–tip edge
has four common neighbors in $J$, so a tip has at most one neighbor in each
$W_i$. A contact map from the four tips to at most five exterior positions
or absence is consequently exhaustive. Several tips may have the same
parent. No prior $K_6$-free assertion is needed for these facts.

For $p\in W_i$, the common neighbors of $i,p$ are precisely its tip contacts
and its neighbors in $D_i=G[W_i]$. Other centers are forbidden by saturation.
This proves the root-codegree formula used by the local numerical reviewer.
There are at most five positions because $i$ already has six neighbors in
$J$. A padded isolated position participates in no packing and can be omitted
from every selection. Any actual spoke in zero or one triangle has an
immediate edge reduction and can be disposed of before the numerical lemma.

## Initial packing and marked core

The fixed objects are

$$
S_0=\{012,035,046,136,145\},
$$

$$
X_0=\{03,04,05,06,12,35,36,45,46\}.
$$

The five triangles are edge-disjoint. The graph $J-X_0$ is exactly the
complete bipartite graph with parts $\{1,2\}$ and $\{0,3,4,5,6\}$, so all
block triangles are covered. Initially mark all fifteen block edges incident
with a center. Every packed tip–tip edge is one of $35,36,45,46$ and is
selected, so the spent-edge condition holds outside this marked set.
The initial deficit is $9-2\cdot5=-1$.

For a center, let a center–tip edge be free when it is not spent by $S_0$,
and required when it is unselected by $X_0$. The three roles have boundary
masks $(0,0),(0,15),(15,15)$, in the order free/required. The replay extracts
these masks directly from the displayed edge sets.

## Contact and exterior completions

Choose contact triangles $ibp$ using free center–tip edges and existing
parent contacts. Every chosen tip occurs once and its parent must not have
been chosen for another tip. This prevents repetition of both $ib$ and
$ip$. Select every chosen tip–parent edge $bp$; it is outside the marked
core and must be selected. Let $U$ be the chosen parent set and let $Q$ be
the parents of the *remaining* required center–tip edges.

This definition of $Q$ handles repeated parents correctly. A parent already
in $U$ may also lie in $Q$ because another unchosen tip uses it. Its spoke
is then selected as required. Chosen contact triangles are covered by their
selected tip–parent edges; unchosen triangles on unselected center–tip edges
are covered by their mandatory center–parent spokes. An initially selected
center–tip edge needs no additional coverage.

There are two safe exterior choices, each with the contact-triangle credit
$-|U|$ added afterward. The chosen tips and parents are in bijection, so
$|U|$ is the number of new contact triangles.

**Full exterior star.** Mark all exterior spokes at $i$. In $D_i$ choose a
triangle packing $T$, an edge-disjoint matching $M$ avoiding vertices of
$U$, and a vertex set $V\supseteq Q$ covering every edge outside
$E(T)\cup M$. Pack $T$ and the triangles coning $M$ to $i$; select
$E(T),M$ and the spokes to $V$. The effective cost is

$$
-|U|+|T|+|V|-|M|.
$$

Avoiding $U$ prevents repetition of the spent center–parent spokes. Site
triangles may contain a vertex of $U$: they contain no center spoke and
cannot collide with a contact triangle merely by sharing a vertex.

**No exterior star.** Mark no exterior spokes at $i$. Select spokes to
$U\cup Q$, choose a maximum matching of $D_i[Q\setminus U]$, pack its
center triangles, and select its matching edges. The cost is

$$
-|U|+|U\cup Q|-\nu_m(D_i[Q\setminus U]).
$$

Every contact-spent unmarked spoke is selected through $U$, and every newly
packed matching spoke is free and selected through $Q\setminus U$.
The matching base edges and all contact edges are selected. No coverage is
claimed for other exterior spokes at this partial site, since they are
unmarked.

For either choice, a triangle on a marked exterior spoke with a tip is
covered by $X_0$, a selected contact edge, or a mandatory spoke. A triangle
on that spoke with two exterior vertices is covered by the full-site rule.
Every triangle on a marked center–tip edge is internal or its unique contact
triangle. Every triangle on a center–center edge is internal by saturation.
These categories exhaust all marked-edge triangles.

## Why the three sites compose

The sets $W_i$ are disjoint. Edges of $D_i$, selected/packed contact edges
and exterior spokes consequently cannot belong to two sites. Two different
contact triangles may share a tip but have distinct center–tip and
tip–parent edges. Within a site, injectivity of the chosen parents and the
matching restriction enforce disjointness. Core triangles have no exterior
edge, and the only core edges used by new contact triangles were declared
free.

Mark the fifteen core edges and the exterior spokes at exactly the full
sites. No tip–exterior edge or other tip star is silently marked. Every
packed edge outside this set is selected. Every triangle on a marked edge is
covered by the preceding classification. Unseen cross-site edges cannot
create new marked-edge triangles: a vertex in $W_j$ is not adjacent to center
$i$ when $i\ne j$. Exterior vertices beyond these exact root neighborhoods
are likewise irrelevant. Arbitrary triangles on selected but unmarked
contact edges need not receive a separate coverage argument.

Thus the exact global deficit is $-1$ plus the three selected local costs.
This is [Puleo's packing–covering edge-reduction condition](https://doi.org/10.1016/j.ejc.2015.03.006),
so it applies in the original ambient graph.

## The averaging kernel

Let $c_{ir}$ be a certified local cost for site $i$ in role $r$. The local
lemma supplies $\sum_r c_{ir}\leq1$ unless an exception already reduces.
Use the three cyclic assignments, not necessarily all six permutations:

$$
\delta_k=-1+\sum_{i=0}^2 c_{i,(i-k)\bmod3},\qquad k=0,1,2.
$$

Every one of the nine local costs appears exactly once in their sum, giving

$$
\sum_k\delta_k=-3+\sum_{i,r}c_{ir}\leq0.
$$

Some assignment has nonpositive deficit. Its actual independently chosen
local witnesses compose by the preceding proof. Costs in different roles
at the same site are counterfactual choices; they need not be simultaneously
realized. They are used in different cyclic assignments.

The boundary masks contain either all tips or no tips. They are invariant
under the eight tip permutations preserving the two missing pairs.
Consequently different local canonical tip relabelings impose no hidden
coordination requirement on the fixed core packing. Exterior vertex labels
can also be transported separately because the three exterior sets are
disjoint.

## Expanded exact replay

Run from the repository root:

```sh
python3 topics/tuza/high-codegree/seven-minus-matching/review-transfer/review.py
```

The replay uses only Python standard-library modules and is read-only by
default. Add `--output /path/to/results.json` to save a report explicitly.
[exercise-sites.json](exercise-sites.json) freezes1295 graph/contact exercise
inputs without prices, singleton verdicts or numerical certificates.
Their completeness in the older bounded domain is supplied separately by
[review-sites](../review-sites/README.md). The stronger analytic theorem is
reviewed in [analytic-verdict.md](analytic-verdict.md).

The independently implemented $Q$-first five-vertex recurrence reconstructs
actual full/partial recipes for all three roles. It imports no producer
routine. The global checker then expands real packed triangles, selected
edges and the exact marked set, and checks all target triangles, edge
disjointness, spent-unmarked inclusion and exact deficit arithmetic.
Every model also includes **all75 possible cross-site edges**, even when
these cause unrelated exterior degrees or book numbers to exceed eleven
and five. The three root degrees and the fifteen block-edge codegrees remain within
the stated upper bounds and are checked directly. A separate $K_5$ private
site with four contacts at one parent exercises exterior codegree eight.

The replay passed3885 single-role expansions,1295 diagonal three-site joins
and1291 mixed-site reductions chosen by the cyclic rule. Four diagonal joins
are not claimed as reductions: they are precisely the local exceptions
handled by the separate review. Across the tests,12890 local choices are
partial and6523 are full. The independently recomputed sum histogram is
$1,7,85,339,450,409,4$ at values $-4,-3,-2,-1,0,1,2$, matching the parent
lemma; the replay does not use this agreement as a completeness argument.

The program also checks the averaging identity symbolically by coefficient
counts, the core role masks and saturation counts, and the finite
common-neighborhood implication in the corollary. There are exactly15
labelled $K_4$-free graphs on five vertices with at least eight edges; each
has eight edges and two independent missing edges. The earlier six-clique
theorem is the separate prerequisite supplying $K_4$-freeness there.

These finite joins are checks of the recipes and bookkeeping. The paper
composition argument and coefficient identity establish the transfer for
arbitrary combinations of sites, without enumerating every site triple.
[results.json](results.json) and [sha256.json](sha256.json) preserve the
recorded outcomes and exact input/source hashes. No proof-assistant or
independent-kernel verification is implied.

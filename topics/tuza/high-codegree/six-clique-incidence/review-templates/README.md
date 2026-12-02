# Independent review of the 41 mixed-star six-clique templates

**Verdict: pass, 2026-12-02.** This is an independently implemented,
agent-assisted mathematical and exact computational review of all41 frozen
templates. The reviewer did not construct these templates. It is non-blind;
no human peer review or Lean/Rocq verification is claimed. **Formal
verification: ⬜ None.**

## Exact scope

Let a six-clique lie in a finite simple graph of maximum degree at most
eleven, each edge in at most five triangles. For every exterior incidence
family in [templates.json](templates.json), the checked template and its
local alternatives give a nonempty packing–covering edge reduction, unless
an already reconstructed singleton reduction applies first. All41 families
pass. The marked edges include all fifteen clique edges, and may include
some exterior spokes according to the actual local graphs.

The earlier partition of592 incidence families, the certificates for550 of
them, and the one-missing-page theorem are separate prerequisites. This
review does not re-audit their completeness or proofs. They have their own
[incidence/certificate review](../review/README.md),
[forest review](../review-forest/README.md), and
[one-missing-page proof and reviews](../../one-missing-page/README.md).
Together these are the components of the [containing theorem](../README.md).

In particular this review does not claim that every six-center certificate
marks all six stars. The point of the second local alternative is precisely
that some exterior spokes remain unmarked.

## The marked-set join

An exterior vertex adjacent to at least two clique centers defines the block
of its clique neighbors. Two blocks cannot contain the same clique pair:
that pair already has four interior common neighbors and has room for only
one exterior common neighbor. Consequently exterior neighborhoods at two
different centers share at most one vertex, and their induced exterior edge
sets are disjoint.

For each frozen template, the Python reviewer independently reconstructs:

- the distinct exterior vertices from the block bitmasks;
- every initial packed clique and page triangle, checking actual edges and
  pairwise edge disjointness;
- the six selected clique edges inside the two stated triples;
- every required exterior spoke, checking all triangles using a clique edge;
- each center's page ordering, positive weight list, core-spent page spokes,
  free page spokes, and required selected spokes.

The `[block, selected_center_bits]` requirement format is checked directly,
including shared exterior vertices. Every crossing pair inside each block
must have at least one selected endpoint spoke. Triangles with all three
vertices in the clique meet the selected within-triple edges. Thus every
triangle using a clique edge is covered, whether or not it was packed.

At a center let $P$ be its page positions, let $C\subseteq P$ be the spokes
already spent by the initial packing $S_0$, and let $R\subseteq P$ be the
required selected spokes. Private spokes are always free. Write $H$ for the
actual exterior graph at that center.

**Full choice.** Mark every exterior spoke at this center. Choose a site
triangle packing $T$, a matching $M$ edge-disjoint from $T$ whose page
endpoints avoid $C$, and a site vertex set $Q$ containing $R$ and covering
all edges of $H$ outside $E(T)\cup M$. Pack $T$ and the center triangles on
$M$, and select $E(T)$, $M$ and spokes to $Q$. The additional effective cost
is $|T|+|Q|-|M|$. Every triangle on an exterior marked spoke is covered by
these choices or by the already checked core requirements. All packed site
edges are selected.

**Partial choice.** Mark no exterior spokes at this center. Select spokes
to $C\cup R$, take a maximum matching of $H[R\setminus C]$, pack its
center triangles and select the matching edges. Its additional effective
cost is

$$
|C\cup R|-\nu_m(H[R\setminus C]).
$$

This choice is sound. The new matching uses only unspent spokes, and all
those spokes are selected because their endpoints lie in $R$. Every
initially spent exterior spoke at this partial site is selected because it
belongs to $C$. Thus all packed unmarked edges are selected. No coverage
claim is made for other exterior spokes at a partial site, because they
are not marked. Required spokes still cover every triangle using a clique
edge.

Choose the cheaper alternative for each actual site graph. Set $F$ to all
fifteen clique edges together with the exterior spokes at precisely the
full sites. Site packings cannot collide with each other: two sites share
at most one exterior vertex. Their site edges cannot meet initial packing
edges, and their center spokes avoid exactly the core-spent set $C$.
Every triangle on a marked edge either uses a clique edge, or has one full
center and two exterior neighbors. These are exactly the triangles checked
above, even when there are arbitrary edges and vertices outside the model.

The two local choices therefore combine into an ambient-valid reduction
whenever

$$
6-2|S_0|+\sum_i c_i\leq0,
$$

where each $c_i$ is an upper bound on the cheaper local effective cost.
The containing definition and smaller-graph extension are
[Puleo's edge-reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006).

## Fresh local domains and prices

For a center, the five other clique vertices form a clique in its link.
An exterior page in a block of size $b$ has weight $b-1$; private neighbors
have weight zero. The other-center neighbor sets of distinct pages are
disjoint, so their positive weights sum to at most five. There are at most
six exterior neighbors, padded by isolated private positions.
Padded positions cannot participate in a matching or a triangle. A selected
padding spoke can be omitted, since it covers no actual edge and no core
requirement refers to a private position. Thus padding preserves every
certificate's ambient validity.

If a spoke lies in zero or one triangle it has an immediate edge reduction.
Otherwise a positive-weight page of weight $w$ and site degree $d$ satisfies
$2\leq w+d\leq5$. A private position has site degree zero as padding, or
degree at least two. These are the only local domain restrictions used by
the independent reviewer.

[local.cpp](local.cpp) enumerates all $2^{15}$ labelled six-vertex graphs
literally, separately tests each of the13 signatures derived from the frozen
templates, and considers all55 boundary states actually needed. It does not
read the producer's canonical site census, expanded profiles, computed
envelopes, or singleton verdicts.

For the full choice the algorithm is $Q$-first. For each selected site set
$Q$ and matching $M$, a memoized recurrence finds the minimum number of
edge-disjoint site triangles needed to cover all still-uncovered edges.
It chooses one mandatory edge and branches over all available triangles
containing it. Triangles containing no mandatory edge can be omitted without
improving this minimization. This differs from the producer's
triangle-packing-first search. Subset minima then permit any subset of the
available spokes and any superset of the required selection.

For every local boundary evaluation the program reconstructs the actual
chosen full or partial certificate and checks its edges, free-spoke
constraints, coverage obligation and exact cost. It maximizes the pointwise
minimum of the two alternatives. The order of these operations is essential:
the choice of full versus partial may depend on the actual graph.

## Positive singleton hints are certificates, not a census assumption

[positive-hints.json](positive-hints.json) contains5582 graph/signature hints
from the investigation. These are search suggestions only. Their claimed
verdicts, completeness and canonical status are not trusted.

[singletons.cpp](singletons.cpp) independently reconstructs a positive full
link certificate for every hint. It builds the five-clique, canonical
disjoint core-contact sets of the stated weights, and the actual site graph.
A breadth-first search over packed link-triangle unions and forced residual
matchings produces $T,M,Q$ with

$$
E((L-E(T))-Q)\subseteq M,\qquad |T|+|Q|\leq|M|.
$$

[check_singletons.py](check_singletons.py) independently rebuilds each link,
expands the packed triangles at its apex and the selected edges, and checks
triangle existence, edge disjointness, every apex triangle, the spent-edge
condition and the integer budget. This is a full singleton reduction in
the ambient graph. The canonical core contacts lose no geometry: disjoint
subsets of a five-clique with prescribed sizes are equivalent under a
permutation of that clique.

Only these positively checked removals and their weight-preserving relabelings
are excluded from the literal labelled domains. Missing hints would enlarge
the domain and make the bound harder; their completeness is unnecessary.
Thus no negative singleton classification is assumed by this review.

## Recorded outcome and reproduction

| Check | Result |
| --- | ---: |
| Frozen global templates |41 |
| Weight signatures / needed boundary states |13 /55 |
| Admissible labelled signature–graph pairs |182,197 |
| Pairs retained after positive transported removals |65,885 |
| Reconstructed singleton certificates |5,582 |
| Directly reconstructed full / partial local choices |314,486 /1,646 |
| Global deficits |40 zero, one $-1$ |

The strictly negative template is orbit541. The5582 singleton certificates
use respectively0,1,2,3 packed link triangles in counts4405,985,179,13.
Every independently computed global deficit equals its frozen value.

From the repository root:

```sh
python3 topics/tuza/high-codegree/six-clique-incidence/review-templates/review.py
```

Python3 and a C++20 compiler are sufficient. The command compiles both
independent C++ programs in a temporary directory and is read-only in the
repository by default, including bytecode files. Add `--output
/path/to/results.json` to save a report, or `--cxx` for a different compiler
command. No nauty, graph library, solver, development profile table, or
workspace-only binary is used.

[results.json](results.json) records all41 per-template bounds and source/input
hashes. The [file manifest](sha256.json) covers the proof note, frozen inputs,
independent sources and recorded result. Generated singleton certificates
and literal local tables are reconstructed on replay rather than committed.
This is ordinary exact computation plus a paper ambient-validity proof;
no proof-assistant or independent-kernel coverage is implied.

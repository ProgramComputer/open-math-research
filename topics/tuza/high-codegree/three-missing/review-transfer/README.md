# Independent review of the three weighted block reductions

**Verdict: accepted for the stated local scope.** This agent-assisted review
found no gap in the multi-parent pricing, positive local certificates, weighted
averaging, or ambient transfer. It independently reproduces the three strict
bounds $136/138$, $23/24$, and $30/32$. **Lean or Rocq verification: none.**

The reviewed inputs are the three seven-vertex blocks obtained from $K_7$ by
deleting a triangle, a four-vertex path, or a three-vertex path together with a
disjoint edge. Their universal vertices are called centers. This is a local
reduction theorem, not a proof of Tuza's conjecture for the full book-five class.
The [parent proof](../README.md) explains the resulting common-neighborhood
restriction and its prerequisite reductions.

## Exact hypotheses and completeness

It suffices that each center has degree at most eleven and every edge incident
with a center lies in at most five triangles. No degree or codegree bound is
used at an unrelated edge. In an edge-minimal counterexample, center spokes in
zero or one triangle have already been excluded by immediate edge reductions.

Write $s$ for the number of centers, $W_i$ for the neighbors of center $i$ outside
the block, and $D_i=G[W_i]$. Every pair of centers already has five common
neighbors in the block. Thus the $W_i$ are pairwise disjoint. Each has at most
five vertices. If tip $b$ has missing-edge degree $d_b$, a center--tip edge has
$5-d_b$ block common neighbors, so its parent set $P_b\subseteq W_i$ has at most
$d_b$ elements. A tip can have two parents; the audit does not discard that
possibility. At an exterior position $p$ the spoke codegree is exactly

$$
d_{D_i}(p)+|\{b:p\in P_b\}|.
$$

It is between two and five for an actual position. Unused isolated positions
pad the domain to five and have value zero. The separate
[contact-first review](../review-sites/README.md) proves completeness of this
domain. The present replay regenerates it through that review's implementation;
it does not claim a third independent enumeration. Neither producer prices nor
producer optimizer verdicts are imported.

## Independent positive pricing

The [C++ oracle](pricing.cpp) fixes a candidate cover first. For each exterior
matching it finds a packing of private triangles covering all residual edges
outside that cover, by branching on the first uncovered edge. It then enumerates
tip--parent matchings and takes the better of the full-star and unmarked-star
constructions. This order differs from the producer's triangle-first oracle.

Let $U$ be the parents used by the chosen contact triangles, and $B$ the tips
whose center spokes are unselected. The required set is

$$
R=\bigcup_{b\in B}(P_b\setminus\{\text{parent chosen specifically at }b\}).
$$

The subtraction removes at most one parent at a tip. In particular, matching a
tip does **not** remove its other parents from $R$. A parent in $U$ can still
belong to $R$ because of another contact. Both possibilities are directly checked.

For the full star, a private triangle packing $A$, a residual matching $M$
avoiding $U$, and a cover $V\supseteq R$ give the cost

$$
-|U|+|A|+|V|-|M|.
$$

For the unmarked star, selecting spokes to $U\cup R$ and a matching in
$D_i[R\setminus U]$ gives

$$
-|U|+|U\cup R|-|M|.
$$

Every winning state is expanded in an actual root/tip/exterior graph. The
checker verifies the packing, matching, exact selected-edge count, coverage of
every triangle meeting a marked edge, and selection of every spent unmarked
edge. Therefore only positive certificates, not a scalar optimality assertion,
are needed for soundness. All 54 exceptional site types are independently
expanded using the separate review's literal singleton certificates as well.

| Missing graph | Site types | Boundary states | Direct local recipes | Strict maximum | Singleton exceptions |
|---|---:|---:|---:|---:|---:|
| Triangle | 4,353 | 23 | 100,119 | 136/138 | 19 |
| Four-vertex path | 22,472 | 26 | 584,272 | 23/24 | 11 |
| Three-vertex path and edge | 32,175 | 15 | 482,625 | 30/32 | 24 |

The exact exception sets agree with the 54 independently verified certificates:
53 ordinary singleton reductions and one augmented singleton reduction. There
are 58,946 retained types and 1,167,016 direct local checks.

## Weighted averaging and integrality

For a template $t$ let $w_t$ be its positive integer multiplicity and $d_t$ its
core deficit. Let $H$ be the tip automorphism group and put

$$
L=|H|\sum_t w_t,\qquad B=\sum_{t,h}w_t d_t.
$$

Let $C(f,q)$ count, with these weights, the appearances of the boundary state
$(f,q)$ over every center role of every template and tip automorphism. For an
actual site $z$, define

$$
N(z)=B+\sum_{f,q}C(f,q)c(z;f,q).
$$

Assign the $s$ formal center roles to the actual centers by all $s$ cyclic
permutations. For a fixed actual center, each formal role appears exactly once
under these permutations. Thus the weighted sum of global deficits is precisely

$$
\sum_{i=1}^s N(z_i),
$$

with total weight $sL$. The driver checks this coefficient identity separately
at each actual center, as well as the constant contribution $sB$. It checks all
literal core templates after every tip automorphism and cyclic center image.
The same tip automorphism is used across the entire block. Linearity suffices;
no independence of sites or ambient symmetry is assumed. The coefficient table
is invariant under tip automorphisms, justifying the domain quotient.

If a site is exceptional, its complete one-center certificate already gives a
reduction. Otherwise each numerator is strictly below $L$, by the table. The
average global deficit is consequently strictly below one. Each actual deficit
is an integer, so some actual template has deficit at most zero. An average
only bounded by one would not suffice. No fractional packing is used as the
final certificate.

## Ambient joins

Mark every block edge incident with a center. At a full-star site also mark all
actual exterior spokes; at an unmarked-star site mark none of those spokes.
Every spent tip--tip edge of a core packing is explicitly selected. Every
chosen contact triangle selects its tip--parent edge. Private triangles select
all their private edges, and coned matchings select their base edges.

Contact matchings use distinct tips and distinct exterior parents. Their tip
spokes must be free in the initial packing. Private matchings avoid the used
parents. Private triangles may share vertices with contact triangles but have
different edges. Across sites, the $W_i$ are disjoint, so no private edge,
tip--parent edge or exterior spoke is used twice. Shared tips and centers alone
do not constitute an edge collision.

A triangle on a marked center--center block edge has no exterior third vertex.
A triangle on a marked center--tip edge either stays in the block or uses one
of the fully enumerated parents. At a full exterior star, its remaining
triangles are private-edge triangles covered by the private certificate.
An edge between distinct $W_i$ cannot complete a triangle through a center.
Thus arbitrary unmodeled cross-site edges are harmless. No tip exterior star
and no unrelated edge is silently marked.

As a cross-check, the driver expands 2,664 complete template instances over 40
mixed or diagonal choices of high-price/multi-parent/private-graph sites. Every
possible edge between distinct exterior sites is added in these probes. All
packing, coverage, spent-edge and exact weighted-sum checks pass. These are
finite stress checks; the preceding argument establishes the universal join.

## Replay and provenance

From this directory:

```sh
python3 check.py
```

Python 3.10 or later and a C++20 compiler are sufficient. The compiler writes
only to a temporary directory. The default command does not modify this package
or generate bytecode caches. An optional `--output PATH` explicitly saves the
report. A complete replay took about fifteen to twenty seconds on the review
machine.

[results.json](results.json) records counts and source/input SHA-256 values.
[sha256.json](sha256.json) records the final package and prerequisite hashes.
The review reuses the separate contact-first census and literal singleton
inputs, and checks the prescribed mixture rows; it does not independently
discover the mixtures. It shares Python/C++ toolchains and elementary graph
representations with the investigation. It is an agent-assisted, non-blind
review with no proof-assistant coverage and no claim of priority.

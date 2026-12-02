# Independent general six-clique site review

**Verdict: accepted, 2 December 2026.** Independent generation verifies
13 weighted site domains with 9,057 types. There are 5,582 literal checked
singleton exclusions and 3,475 conservative retained types. Every one of
464,083 retained boundary coordinates has an independently reconstructed
local witness, and every upper-envelope coordinate is checked after all
allowed page relabelings. **Lean/Rocq verification: ⬜ None.** This is an
agent-assisted, non-blind review of local inputs to a six-center argument.
The global templates, their budgets, and their coverage have a separate
review.

## Hypotheses and the complete full-link domain

Work in a finite simple graph of maximum degree at most eleven and
maximum edge triangle-codegree at most five, with a specified six-clique
$C$. Assume no nonempty edge reduction exists. The preceding
[incidence review](../review/README.md) reduces attention to 42 exterior
incidence families. Those families, with their original zero-based
profile identifiers, are included in
[residual-families.json](residual-families.json). This review conditions
on that already audited list; it does not repeat the 592-family census.

Every clique edge has four common neighbors inside $C$, hence at most
one outside. If $B_p=N(p)\cap C$ and $|B_p|\geq2$, distinct exterior
vertices have $|B_p\cap B_q|\leq1$. Fix a center $c\in C$. Its pages
are those exterior vertices adjacent to $c$ and at least one other
clique vertex. A page has weight $w=|B_p|-1$, the number of its contacts
among $C\setminus\{c\}$. These contact groups are disjoint. Therefore
the sorted weight signature $w=(w_0,\ldots,w_{k-1})$ has positive entries,
$k\leq5$, and $\sum_iw_i\leq5$.

Five clique neighbors leave at most six exterior neighbors at $c$.
The first $k$ exterior positions are its pages; the other $6-k$ are
possible private neighbors, which meet no other clique vertex. Let $P$
be the graph among the six exterior positions.

An irreducible graph has no edge in zero or one triangles. A triangle-free
edge can be deleted; for an edge $ab$ in the unique triangle $abc$, take
$F=\{ab\}$, packing $\{abc\}$ and selected edges $\{ac,bc\}$. Hence
every actual edge has triangle-codegree at least two. At a page,

$$
\mathrm{codeg}_G(c,p_i)=w_i+d_P(i),\qquad
2\leq w_i+d_P(i)\leq5.
$$

For a private neighbor its codegree equals its degree in $P$, so a
private position has degree at least two when present. Degree zero
represents absence; degree one is forbidden. All private degrees are
automatically at most five. A page remains present when its degree in
$P$ is zero, which is allowed if its weight is at least two.

These conditions describe the entire link at $c$: a five-clique, the
disjoint contact groups of the pages, and all edges of $P$. No
connectedness assumption is made. Private link components disconnected
from the five-clique are included. Optional isolated private positions
are omitted from the actual link rather than treated as neighbors.

The only local isomorphisms used in the domain quotient permute exterior
positions of equal weight, including all zero-weight private positions.
Exchanging two equal-weight pages can be accompanied by exchanging their
equal-sized contact groups in the five-clique. Thus this quotient is
valid for full-link singleton tests. Boundary labels are restored for
the price envelopes below.

## Independent domain generation and singleton exclusions

The thirteen signatures are independently derived from all six centers
of all 42 residual families. For each signature, all $2^{15}$ exterior
edge masks are enumerated. Orbits are closed under adjacent
transpositions within each equal-weight class, rather than importing the
producer's permutation tables. The least numerical edge mask represents
each orbit.

| Signature | Admissible types | Retained types |
|---|---:|---:|
| empty | 78 | 55 |
| $(1)$ | 237 | 98 |
| $(1,1)$ | 544 | 183 |
| $(1,1,1)$ | 698 | 193 |
| $(1,1,1,1)$ | 608 | 189 |
| $(1,1,1,1,1)$ | 305 | 122 |
| $(1,1,1,2)$ | 1,612 | 667 |
| $(1,1,2)$ | 1,488 | 502 |
| $(1,1,3)$ | 890 | 453 |
| $(1,2)$ | 750 | 188 |
| $(1,2,2)$ | 1,266 | 578 |
| $(2)$ | 197 | 65 |
| $(2,2)$ | 384 | 182 |
| Total | 9,057 | 3,475 |

Each excluded full link $L$ has an edge-disjoint link-triangle packing
$R$, a matching $M$ in $L-E(R)$, and a link vertex set $Q$ satisfying

$$
E(L)\setminus(E(R)\cup M)\subseteq E(Q,V(L)),
\qquad |R|+|Q|\leq|M|.
$$

The ambient packing is $R\cup\{cab:ab\in M\}$ and the selected set is
$E(R)\cup M\cup\{cq:q\in Q\}$. These cover every triangle at $c$,
select every packed edge outside $c$, and have deficit
$|R|+|Q|-|M|\leq0$. This is an ambient-safe
[Puleo reduction](https://doi.org/10.1016/j.ejc.2015.03.006) toward
[Tuza's inequality](https://doi.org/10.1007/BF01787705).

[singleton-certificates.json](singleton-certificates.json) contains all
5,582 exclusions as literal triangles, matching edges and cover vertices:
4,405 have $R=\varnothing$ and 1,177 are augmented. Every certificate is
checked directly in the reconstructed full cone. Retained types are a
conservative complement; there is no claim that they avoid every other
reduction, or that every retained type is globally realizable.

## Exact boundary interface and the two marking choices

The core packing is assumed to use only clique edges and page spokes,
with no edge between two exterior vertices. This is the interface used
by the separately reviewed global templates. At center $c$, let $S$ be
the page positions whose spokes are already spent by that packing, and
let $Q$ be the required selected page spokes. Core triangles and all
triangles containing a clique edge must be covered by the global core
cover and these requirements. Their coverage is not re-proved by a
single-site price.

All clique edges are marked. At each center one may independently use
either of the following local choices. Costs are additional selected
edges minus twice the number of additional packed triangles; clique-edge
cover cost and the initial packing's credit are accounted for globally.

**Mark all exterior spokes at this center.** Choose a triangle packing
$R$ wholly in $P$, a matching $M$ in $P-E(R)$ avoiding the page positions
$S$, and a set $U$ of actual exterior neighbors containing every page
position in $Q$. Require $E(P)\setminus(E(R)\cup M)$ to be covered by
$U$. Pack $R$ and the center triangles on $M$; select $E(R)$, $M$, and
the spokes to $U$. The local cost is

$$
|R|+|U|-|M|.
$$

Every triangle at $c$ involving two exterior vertices is covered locally.
The contact triangles involving another clique vertex are covered by
the global core requirements. All packed exterior edges are selected.

**Leave all exterior spokes at this center unmarked.** Select the union
$S\cup Q$. This includes every core-packed spoke now outside the marked
set. Choose a maximum matching $M$ in $P[Q\setminus S]$, pack its center
triangles, and select each matching edge. The matching uses only unspent
spokes already required in $Q$. Every new triangle's three edges are
selected: two spokes were included in $S\cup Q$, and its matching edge
is now added. Therefore the local deficit is exactly

$$
|S\cup Q|-\nu_m(P[Q\setminus S]),
$$

where $\nu_m$ denotes maximum matching size. Each extra matching edge
costs one and its packed triangle earns two credits. No triangle using
an unmarked exterior spoke needs coverage merely for using that spoke.
In particular a triangle with $c$ and two exterior vertices contains no
marked edge in this mode. This is the essential distinction from a
vertex reduction deleting the whole center.

Take the minimum of these two valid local costs. The mode may depend on
the actual site and boundary. This gives the quantifier “for every site,
there exists a suitable local marking choice”; no uniform marking choice
for all site graphs is asserted or needed.

## Global compatibility of the local marking choices

The resulting marked set is the clique edges together with the exterior
spokes at whichever centers chose the first mode. It is nonempty because
all clique edges are included. A triangle on a marked clique edge is
covered by the global core requirements. A triangle using a marked
exterior spoke is either a contact triangle covered globally or a
two-exterior-vertex triangle covered by the first mode's site witness.

Two exterior vertices can share at most one clique neighbor: otherwise
their two blocks would share a clique pair. Hence an edge between
exterior vertices belongs to at most one center's site. This prevents
matching and triangle-packing edge collisions between different sites.
Exterior spokes have different clique endpoints at different sites.
Within each site, the matching avoids spent page spokes, and the initial
core packing has no exterior-to-exterior edge. These facts give packing
compatibility when the local witnesses are attached to a valid core.

Every packed exterior-to-exterior edge is selected. A core-packed spoke
is either marked in the first mode or selected through $S$ in the
second. New second-mode triangles have every edge selected. Thus every
packed edge outside the global marked set is selected, as required for
extension from the remaining graph. Arbitrary unseen exterior edges and
triangles do not invalidate this statement. The budgets and core
requirements for the actual 41 global templates remain the separate
template review's responsibility.

## Independent prices and labelled upper envelopes

For a signature of length $k$, set $n=2^k$. A table coordinate is

```text
free * n + required
```

where `free` is the page-spoke mask complementary to $S$, and `required`
is the mask $Q$. The independent C++ constructor computes first-mode
prices by enumerating triangle packings and covers, then completing the
forced residual matching with an independently implemented matching
oracle. The producer enumerates matchings before covers. The alternative
cost is checked again in Python by enumerating all 76 matchings on six
positions. Every returned mixed-price coordinate is checked using its
actual packing/matching/cover witness.

The original exploratory audit matched all 464,083 old and mixed
coordinates to the producer tables. Of the mixed witnesses, 463,711
choose the full-star mode and 372 strictly improve it using the new
unmarked-spoke mode. These are witness counts, not a claim about the
number of globally necessary sites.

[upper-envelopes.json](upper-envelopes.json) has one row per signature,
with `weights` and the `cost` array in the coordinate order above. Its
entry is the maximum mixed price over all retained types and all
weight-preserving page relabelings. The checker explicitly expands those
permutations. Private permutations were already quotiented and do not
change boundary bits. This directly verifies a valid upper bound for
every labelled actual site. It also independently agrees with the
producer's compressed orbit-key envelope: an ordered pair of page masks
is determined within each weight class, up to permutation, by its two
cardinalities and intersection cardinality.

The upper envelope has the order

$$
\max_{\text{actual site and labels}}\ \min_{\text{two local modes}}\
\text{local deficit}.
$$

Local choices achieving these bounds can be combined because of the
packing and marked-set compatibility proved above. A global optimizer is
not rerun by this package.

## Portable read-only replay and identifiers

Run from this directory:

```sh
python3 check.py
```

This requires Python 3 and a C++17 compiler named `c++`. It independently
regenerates the weighted domains, checks all 5,582 literal singleton
certificates, reconstructs all 464,083 retained mixed-price witnesses,
and checks all labelled upper envelopes. Compilation occurs in a
temporary directory. No producer file, scratch directory, nauty, or
third-party Python package is an input. The default is read-only.

For fresh matching-first reconstruction of the singleton certificates too:

```sh
python3 check.py --rediscover-singletons
```

The independent program recovers all 5,582 positive removals and checks
each new witness. This option still uses a conservative retained set; a
negative singleton claim is unnecessary for the local proof. The fresh
[recorded-run.json](recorded-run.json) records this stronger replay and
source/data hashes. Use `--output PATH` to save a result, or
`--export-retained PATH` for all 3,475 retained type identifiers and
reconstructed graph6 links. Only those explicit options request
persistent writes.

A type identifier is its weight signature and the least 15-bit exterior
edge mask under weight-preserving permutations. Exterior positions
$0,\ldots,k-1$ are pages and positions $k,\ldots,5$ are possible private
neighbors. Edge-mask bits are

```text
01 02 03 04 05 12 13 14 15 23 24 25 34 35 45
```

Literal singleton link labels are the five clique neighbors $0,\ldots,4$
followed by all pages and then present private positions in exterior
position order. Page contact groups occupy consecutive blocks of clique
neighbor labels of sizes given by `weights`. The ambient cone center is
a new vertex.

This review is independent reconstruction after reading the proposed
argument, not blind review or a human review. It verifies local domain
completeness, every positive singleton exclusion, both marked-set
alternatives, and the exact upper envelopes. It does not certify the
41 global template budgets, the separate one-missing-page theorem, or a
full graph-class theorem. No Lean/Rocq statement is proved here, and no
git or remote action was taken.

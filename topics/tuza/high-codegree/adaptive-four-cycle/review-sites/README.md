# Independent C4-missing site census and singleton review

**Verdict: accepted, 2 December 2026.** Independent contact-first
enumeration verifies 42,684 local types. All 31,599 claimed positive
singleton removals have independently reconstructed and directly checked
certificates, leaving the exported 11,085 conservative types. All eight
labelled boundary maps are checked. **Lean/Rocq verification: ⬜ None.**
This is an agent-assisted, non-blind local review. It does not verify site
price values, profile dominance, or the adaptive three-center coverage.

## Complete site geometry

The induced core is $K_7-E(C_4)$, with three universal centers and four
tips. Tip indices $0,1,2,3$ have missing edges $01,12,23,03$; their
remaining internal tip edges are $02,13$.

At a center $c$, six core neighbors leave at most five exterior
neighbors under degree at most eleven. A center pair already has five
core common neighbors, so the triangle-codegree cap five prevents any
shared exterior neighbor. A center–tip edge has three core common
neighbors, hence each tip has at most two contacts in the exterior
neighborhood of $c$.

Encode the five padded exterior positions by a graph $P$ and four
five-bit masks $A_0,A_1,A_2,A_3$, each of size at most two. The full
center-neighbor codegree of exterior position $v$ is

$$
d_P(v)+|\{i:v\in A_i\}|.
$$

This total is zero, representing an absent position, or between two
and five. Codegree-zero and codegree-one actual spokes give immediate
reductions, so they may be omitted in an irreducible graph. Isolated
positions of $P$ with at least two contacts remain present. Disconnected
exterior components are allowed. These conditions reconstruct the
entire link, not a truncated subgraph.

This local domain uses only the degree cap at the centers and codegree
caps on their incident edges. No cap elsewhere is needed for the
singleton certificate extension below.

## Independent enumeration and labels

Instead of the producer's exterior-graph-first quotient, the independent
enumerator first sorts the five actual tip-contact columns. It enumerates
all 969 contact multisets, quotients by the eight tip automorphisms to
190 contact orbits, and enumerates all exterior graphs under the exact
joint contact stabilizer. Actual contact masks are used; equal column
weights alone do not justify exchanging columns.

Each joint orbit is then mapped to the graph-first identifier. The
result is exactly 42,684 types representing 32,834,689 labelled
admissible sites. The original audit compared every canonical tuple
with the producer, not merely the counts. The canonical textual domain
has SHA-256

```text
83b328edf95ecd022d5d9f5f618b8695a2873008625b9811fa8e2e6378fffb9a
```

A type is `(exterior_mask,A0,A1,A2,A3)`. Exterior graph bits are

```text
01 02 03 04 12 13 14 23 24 34
```

Type IDs start at zero in lexicographic order on these canonical tuples.
In full-link labels the two other centers are $0,1$, tips are $2,3,4,5$
in fixed tip order, and active exterior positions are appended from six
onward in exterior-position order. Absent positions are omitted. The
ambient cone center is a new vertex labelled by the link order.

[boundary-maps.json](boundary-maps.json) contains the eight exact maps on
the 256 boundary coordinates `16*free+required`. If $h$ is a tip
automorphism, its map is $(f,q)\mapsto(h(f),h(q))$. Both masks use the
four fixed tip indices, not compressed exterior labels. The independent
checker derives every map from the missing cycle and verifies the file.

## Positive singleton certificates

For the full link $L$ at $c$, each certificate gives a link triangle
packing $R$, a matching $M$ in $L-E(R)$, and $Q\subseteq V(L)$ with

$$
E(L)\setminus(E(R)\cup M)\subseteq E(Q,V(L)),\qquad
|R|+|Q|\leq|M|.
$$

The ambient packing and selected edges are

$$
S=R\cup\{cab:ab\in M\},\qquad
X=E(R)\cup M\cup\{cq:q\in Q\}.
$$

$M$ prevents repeated center spokes and avoids the edges of $R$.
Every triangle through $c$ is covered by its link edge or a selected
spoke. Every packed edge outside $c$ is selected, and the budget is
$|X|-2|S|=|R|+|Q|-|M|\leq0$. This is an ambient-safe
[Puleo reduction](https://doi.org/10.1016/j.ejc.2015.03.006) toward
[Tuza's inequality](https://doi.org/10.1007/BF01787705). Arbitrary external
triangles sharing a selected link edge cannot cause a packing-extension
collision.

The independent reconstruction uses matching-first enumeration with
edge-branching minimum covers. The producer uses cover-first forced
matching completion. Every newly reconstructed positive was checked in
the actual ambient cone, including triangle existence, packing
disjointness, complete center-triangle coverage, the outside-edge
condition, and integer budget.

| Checked outcome | Count |
|---|---:|
| Ordinary, $R=\varnothing$ | 25,904 |
| Augmented, $R\ne\varnothing$ | 5,695 |
| All positive removals | 31,599 |
| Tight certificates / slack-one certificates | 31,093 / 506 |
| Conservatively retained types | 11,085 |

Retained types are not asserted irreducible by other methods. No
negative optimizer result is needed to keep them safely.

## Compact hints and exact data joins

[positive-hints.json](positive-hints.json) stores only four integers per
removal:

```text
[domain_id, R_edge_mask, M_edge_mask, Q_vertex_mask]
```

The two edge masks refer to **present full-link edges** in graph6 pair
order: increasing larger endpoint, then increasing smaller endpoint,
skipping absent edges. They are not the ten-bit exterior graph mask.
The vertex mask uses the actual full-link labels specified above. The
checker rebuilds those labels, decomposes $R$ into actual edge-disjoint
triangles, and checks each positive certificate directly. The file also
stores the canonical-domain digest, preventing a type-order mismatch.

[retained-sites.json](retained-sites.json) has the exact schema

```text
[domain_id, exterior_mask, parent0, parent1, parent2, parent3]
```

It has 11,085 rows in original canonical order. The five integers after
the ID are the type key used by the price/dominator/tree review. The
checker derives this file as the exact complement of the checked
positive IDs in the complete census and compares every row. Thus the
transfer review can join by `tuple(row[1:])`, without depending on any
graph6 or temporary solver output.

## Offline read-only replay

From this directory:

```sh
python3 check.py
```

Only Python 3's standard library is needed. Default replay independently
regenerates the census, reconstructs all full-link labels, directly
checks all compact positive hints, and verifies the retained-domain and
boundary-map joins. It is read-only and has no producer or scratch
dependency.

For fresh reconstruction of all positives rather than using hints:

```sh
python3 check.py --rediscover-singletons
```

This also requires a C++17 compiler named `c++`, compiles
[singletons.cpp](singletons.cpp) in a temporary directory, and checks all
newly found certificates again. The original independent full
reconstruction took about 106 seconds. A repeated long reconstruction
is optional; the compact hints are already complete positive witnesses.

[recorded-run.json](recorded-run.json) records the standalone witness
replay and hashes. `--output PATH` saves a new result;
`--export-certificates PATH` expands all hints into literal JSONL triangle,
matching, and cover records. Those options alone request persistent
writes. Optional `--compare-scratch PATH` compares the producer's
`cycle4-domain`, its positive classifications in `cycle4-full-prices`,
and `cycle4-perm`. Price values are deliberately not compared by this
local review.

No additional structural exclusion is used in this package: all
original 11,085 retained types are exported for the adaptive proof.

This review is independent reconstruction after reading the proposal,
not blind review. Its scope is the complete local geometry/domain,
all 31,599 positive singleton removals, and the exact exported labels
and data joins. The numerical site prices, additional local recipes,
profile maxima/dominance, and adaptive global coverage are outside
scope. No Lean/Rocq proof, full graph-class resolution, priority claim,
git action, or remote action is made.

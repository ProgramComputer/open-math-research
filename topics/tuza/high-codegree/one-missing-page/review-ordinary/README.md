# Independent restriction of ordinary six-clique sites

**Verdict: accepted, 2 December 2026.** All 305 admissible ordinary site
types are independently enumerated; 183 have explicit, checked singleton
reductions, leaving the 122 types exported here. This is an agent-assisted,
non-blind mathematical and computational review. **Lean/Rocq verification:
⬜ None.** The subsequent six-center transfer and upstream clique/page
exclusions have separate reviews.

## Exact conditional statement

Let $G$ be a finite simple graph of maximum degree at most eleven and
maximum edge triangle-codegree at most five. Suppose $K\cong K_6$ has
exactly one exterior page on each of its edges except $uv$, which has
none, and the fourteen page vertices are mutually distinct. An ordinary
center is a vertex of $K\setminus\{u,v\}$.

If $G$ admits no nonempty packing–covering edge reduction, then every
ordinary center's full link is among the 122 exported types. This is a
conditional local restriction toward [Tuza's inequality](https://doi.org/10.1007/BF01787705),
$\tau(G)\leq2\nu(G)$. It is not a full resolution or an assertion that
every retained type is globally realizable.

## Complete local domain

Every edge of a graph with no such reduction lies in at least two
triangles. A triangle-free edge can be deleted. For an edge $ab$ in the
unique triangle $abc$, take marked edges $F=\{ab\}$, packing
$S=\{abc\}$, and selected edges $X=\{ac,bc\}$. Every triangle on $F$
meets $X$, every packed edge outside $F$ is selected, and $|X|=2|S|$.

An exterior vertex cannot meet three clique vertices: it would be the
page of multiple clique edges, contradicting either the absence of the
page on $uv$ or the distinct-page condition. At an ordinary center $c$,
the five clique neighbors and their five distinct pages account for ten
neighbors. There is at most one extra neighbor, and that neighbor meets
no other clique vertex.

Thus the full link at $c$ is a five-clique on the other clique centers,
five page vertices each attached to its designated center, an optional
private vertex, and a graph $P$ on the five pages plus that possible
private vertex. For a page $p$ on $cd$,

$$
\mathrm{codeg}_G(c,p)=1+d_P(p),
$$

so $1\leq d_P(p)\leq4$. For a present private vertex $z$,

$$
\mathrm{codeg}_G(c,z)=d_P(z)\geq2.
$$

Its degree is automatically at most five. Degree zero in the sixth
position represents absence, and degree one is forbidden. These are
exactly the enumerated conditions. In particular a degree-five private
vertex is allowed. The full link is connected: the pages attach to its
five-clique, and a present private vertex meets at least two pages. Its
order is ten or eleven and all its degrees are between two and five.
No triangle at the ambient center is omitted by this link description.

## The 183 literal reductions

For a full link $L$ at $c$, a certificate gives an edge-disjoint triangle
packing $R$ in $L$, a matching $M$ in $L-E(R)$, and a vertex set $Q$ with

$$
E(L)\setminus(E(R)\cup M)\subseteq E(Q,V(L)),
\qquad |R|+|Q|\leq|M|.
$$

Use the ambient packing and selected edges

$$
S=R\cup\{cab:ab\in M\},\qquad
X=E(R)\cup M\cup\{cq:q\in Q\}.
$$

$M$ avoids $E(R)$ and prevents repeated spokes, so $S$ is edge-disjoint.
Every triangle at $c$ corresponds to a link edge selected in $E(R)\cup M$
or incident with $Q$. Every packed edge outside $c$ belongs to $X$.
Furthermore $|X|-2|S|=|R|+|Q|-|M|\leq0$. This is the standard
[Puleo reduction](https://doi.org/10.1016/j.ejc.2015.03.006).
Taking $F$ to be all spokes at $c$ also gives a nonempty edge reduction.
Arbitrary exterior triangles sharing link edges cannot cause a packing
extension collision, since every packed link edge is selected in $X$.

[positive-witnesses.json](positive-witnesses.json) contains all 183
certificates as literal triangle lists, matching edge lists, and vertex
cover lists. The checker rebuilds the ambient cone, verifies actual
triangles, packing disjointness, coverage of every triangle at the center,
the outside-edge condition, and the exact budget. It does not trust a
stored cost or an optimizer status.

| Outcome | Count |
|---|---:|
| Ordinary singleton certificates, $R=\varnothing$ | 135 |
| Augmented singleton certificates, $R\ne\varnothing$ | 48 |
| Removed types with checked positive certificates | 183 |
| Conservatively retained types | 122 |
| Retained order ten / order eleven | 3 / 119 |

Every excluded type has a checked reduction. No negative optimization
claim is needed to retain the other types safely.

## Type identifiers and labels

Exterior positions $0,1,2,3,4$ are the five pages and position $5$ is the
possible private vertex. The type identifier is the least 15-bit edge
mask in its $S_5$ orbit, where $S_5$ permutes the five page positions and
fixes position five. Bits run in the following order:

```text
01 02 03 04 05 12 13 14 15 23 24 25 34 35 45
```

For certificate link labels, clique vertices are $0,\ldots,4$, their
corresponding pages are $5,\ldots,9$, and the private vertex, when present,
is $10$. The ambient cone center is a new vertex. These two label systems
are deliberately specified separately.

[type-identifiers.json](type-identifiers.json) exports the numeric mask,
graph6, order, and removal/retention outcome for all 305 types.
[retained-types.json](retained-types.json) gives those fields for the 122
retained types, while [retained-links.g6](retained-links.g6) is their plain
graph6 list in the same order.

## Portable replay and independence

Run from this directory:

```sh
python3 check.py
```

The default is read-only and needs only Python 3. It enumerates all
$2^{15}=32,768$ edge masks and closes orbits under four adjacent
transpositions, giving exactly $S_5$. All 19,941 admissible labelled
patterns form 305 types. It independently rebuilds their link graphs,
checks every positive certificate, and proves that the removed and
retained exports partition the entire domain. No nauty, third-party
Python package, producer data, or scratch file is an input.

For a fresh independent reconstruction of all singleton outcomes:

```sh
python3 check.py --rediscover
```

This additionally requires a C++17 compiler named `c++` and builds
[reconstruct-singletons.cpp](reconstruct-singletons.cpp) in a temporary
directory. That program enumerates link triangle packings and matchings
first, then computes a minimum cover of the remaining edges by edge
branching. The producer instead enumerates covers and extends forced
matchings. The fresh program recovers 183 positive reductions and the
same 122 retained types; every newly recovered certificate is also
directly checked in Python.

The independent review first regenerated the 305/122 tables and compared
them with the exploratory producer. The portable replay instead uses
only the material included here. The reviewer read the proposed argument,
so this is independent reconstruction rather than blind review. The
mathematical connection to Tuza and ambient safety above are paper
arguments, not Lean/Rocq formalizations.

[recorded-run.json](recorded-run.json) records a fresh replay with
rediscovery, exact counts, and SHA-256 hashes. Use `--output PATH` only
when a persistent result file is desired. Without that option the checker
prints its result and leaves the package unchanged.

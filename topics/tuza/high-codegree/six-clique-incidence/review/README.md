# Independent six-clique incidence-screen review

**Verdict: accepted, 2 December 2026.** Independent generation gives
185,521 labelled exterior incidence families and 592 orbits. All 550
positive orbits have reconstructed literal packing–covering reductions.
An independent complete replay of this construction leaves exactly the
same 42 orbits. **Lean/Rocq verification: none.** This is an agent-assisted,
non-blind review of a structural screen, not a full six-clique reduction
or a full resolution of Tuza's conjecture.

## Geometry and precise scope

Let $C$ be a specified six-clique in a finite simple graph. Suppose every
clique edge lies in at most five triangles. Each already has four common
neighbors inside $C$, so at most one outside vertex meets both endpoints.
For an exterior vertex $p$ put $B_p=N(p)\cap C$. Retain only blocks with
$|B_p|\geq2$. For distinct retained exterior vertices,

$$
|B_p\cap B_q|\leq1.
$$

Conversely every family of subsets of a labelled six-set, each of size
at least two with pairwise intersections at most one, is an incidence
profile compatible with the clique-edge bound: attach one exterior
vertex to each block and take no edges between exterior vertices. The
profile ignores vertices meeting $C$ zero or one times, and ignores all
edges between exterior vertices. It is therefore not a description of
the whole exterior graph.

The reviewed conclusion is: if this profile belongs to one of the 550
positive orbits, the ambient graph has a nonempty edge reduction. No
maximum-degree assumption or triangle-codegree bound on other edges is
needed for these certificates. The 42 surviving profiles fail this
particular construction; no general irreducibility claim is made for them.

## Independent complete incidence census

The producer first chooses blocks of size at least three and then any
subset of the remaining two-element blocks. The independent generator
instead considers the first undecided clique pair. Either it has no
exterior common neighbor, or its unique exterior neighbor has one of the
sixteen possible blocks containing that pair. Choosing a block decides
all pairs inside it at once. No later block may reuse a decided pair.

This recursion generates each family exactly once: in any target family
the first undecided pair is absent or has exactly one block containing it,
which determines its unique branch. There are 185,521 leaves. The
implementation checks duplicate freedom explicitly.

Independent orbit closure uses the five adjacent transpositions of the
six clique labels. These generate $S_6$ without importing the producer's
720-entry permutation table. Closure partitions all labelled families
into 592 orbits. Every producer representative occurs exactly once among
these orbits; every reported orbit weight and unpaged-pair count agrees.
The original exploratory audit also checked the source model/input order
against the certificate rows. The compact portable table here stores
each model and its certificate together in the same row.

## Construction and ambient extension

Let $A$ be an edge-disjoint triangle packing inside $C$, and let
$X_0\subseteq E(C)$. Call a clique edge safe if every triangle wholly
inside $C$ containing it meets $X_0$. Require all edges of $A$ to be safe
and let

$$
b=2|A|-|X_0|\geq0.
$$

For every exterior block $B_p$, choose a matching $M_p$ on unused safe
edges of $C[B_p]$, avoiding $E(A)$. Let $W_p$ be its endpoints. Let
$Q_p\subseteq B_p$ cover the graph with edges

$$
\{e\in E(A)\setminus X_0:e\subseteq B_p,\ e\cap W_p=\varnothing\}.
$$

If $\sum_p|Q_p|\leq b$, use

$$
S=A\cup\{pab:ab\in M_p\},\qquad
X=X_0\cup\{pw:w\in W_p\cup Q_p\}.
$$

This explains the producer's cost calculation. The extra page triangles
pay for their own two selected spokes; those spokes can simultaneously
cover exterior triangles using the original packing's clique edges.
Only the extra $Q_p$ spokes are charged against $b$. Thus the phrase
“core-only” refers to using incidence information alone: some packed
triangles can contain exterior page vertices.

The packing is edge-disjoint. The matchings avoid the original packing;
within a block, the matching prevents repeated exterior spokes; between
blocks, pair-disjointness prevents repeated clique edges, and exterior
spokes have different exterior endpoints. Consequently

$$
|X|-2|S|\leq |X_0|-2|A|+\sum_p|Q_p|\leq0.
$$

Take $F=E(S)\setminus X$. All packed exterior spokes were selected, so
$F$ contains only clique edges. It is nonempty: the nonempty initial
packing has $3|A|$ edges whereas $|X_0|\leq2|A|$. Every packed edge
outside $F$ is selected in $X$ by definition.

Every triangle on $F$ inside $C$ is covered because its marked clique
edge is safe. A triangle on $F$ with an exterior vertex has that vertex's
unique block. If its clique edge is in $M_p$, both exterior spokes are
selected. Otherwise its marked edge is in $E(A)\setminus X_0$ and one
spoke is selected through $W_p$ or $Q_p$. No other triangle on a marked
clique edge exists under the clique-edge bound. This is a nonempty edge
reduction in the [Puleo framework](https://doi.org/10.1016/j.ejc.2015.03.006)
toward [Tuza's inequality](https://doi.org/10.1007/BF01787705).

Arbitrary edges between exterior vertices cannot create a new triangle
on a clique edge. Additional vertices meeting the clique at most once
cannot do so either. Exterior triangles sharing packed spokes cannot
cause a packing extension collision, because every such spoke is in
$X$. This is why no unrecorded exterior edge is assumed absent.

## Literal certificates and independent search

For every positive row, the independent Python program rebuilds the core
packing, computes the safe set without trusting the stored value,
enumerates all 76 matchings of six vertices, and finds each residual
cover by a separate edge-branching algorithm. It then reconstructs the
full $S,X,F$ as literal triangles and edges from the compact
[profiles.json](profiles.json) table.

The checker adds all edges between exterior vertices and adds one vertex
with singleton clique incidence at each clique vertex plus a vertex with
no clique incidence. All edges invisible to the profile are then
saturated. In this upper graph it directly checks actual triangles,
edge-disjointness, nonempty $F\subseteq E(C)$, the budget, every packed
edge outside $F$, and every triangle on every marked edge. The upper
graph need not satisfy a book bound on its non-clique edges; the proof
above allows this stronger test. The paper argument covers any number
of further vertices with at most one clique neighbor.

The separate C++ replay [search.cpp](search.cpp) enumerates all 256
initial packing edge sets and all affordable clique covers, retaining
12,825 safe core trials. It enumerates packings before covers and orders
trials by available surplus; the producer uses covers first. Its minimum
vertex-cover table is computed by direct enumeration of all 64 vertex
subsets, independently of the Python reconstruction's edge branching.
All 592 success/failure statuses agree with the producer.

| Outcome | Orbits | Labelled families |
|---|---:|---:|
| Checked positive reductions | 550 | 180,644 |
| Unresolved by this construction | 42 | 4,877 |
| Total | 592 | 185,521 |

Among the reconstructed positives, 535 have budget slack zero and 15
have slack one. The rows carrying `null` in
[profiles.json](profiles.json) are the residuals. They are not Tuza
counterexamples and are not asserted realizable under any additional
parent hypotheses.

## Compact table and reproducible read-only replay

All necessary data are included in [profiles.json](profiles.json). Row
indices, starting at zero, are preserved from the reviewed producer's
592-type list. Each row has the form

```text
[exterior_blocks, orbit_weight, unpaged_pair_count, core_certificate]
```

A block is a six-bit mask of its neighboring clique vertices labelled
$0,\ldots,5$. A positive core certificate is `[selected_mask, packing_mask]`.
Both are edge masks with bits in this order:

```text
01 02 03 04 05 12 13 14 15 23 24 25 34 35 45
```

The packing mask is the union of the initial packing's edges. The checker
independently decomposes it into triangles, computes its safe edges and
budget, and reconstructs all exterior matchings and covers. No redundant
stored safe-set, cost, or optimizer status is trusted. A `null` certificate
marks one of the 42 residuals.

From this directory, the standard-library Python replay is

```sh
python3 check.py
```

It independently regenerates all 185,521 labelled families and 592 orbits,
checks every table entry and orbit weight, reconstructs all 550 positive
certificates, and directly checks their ambient validity. It requires
only Python 3. No nauty, producer file, or scratch directory is an input.
The default is read-only and prints its results.

To also replay every finite construction success/failure status:

```sh
python3 check.py --audit-search
```

This additionally requires a C++17 compiler named `c++`; it builds the
independent search in a temporary directory. The complete method gives
exactly 550 positive and 42 residual orbits, with **no extra cases** beyond
the supplied 550. These 42 are failures of this construction, not of every
possible reduction. The default positive replay does not need negative
search results to validate its 550 reductions.

Use `--output PATH` for a persistent result and
`--export-certificates PATH` to write the fully reconstructed literal
triangles, selected edges, marked edges, and exterior matchings/covers.
Those explicit options are the only persistent writes. The fresh
[recorded-run.json](recorded-run.json) includes the complete-search check,
counts, and SHA-256 hashes of the code and compact data.

This review read the proposed construction and is not blind. It checks
the precise screen and ambient extension stated here. It does not supply
reductions for the 42 surviving profiles, verify a full six-clique theorem,
make a priority claim, or provide a Lean/Rocq proof. The parent's
mathematical glue and four-edge linear-forest corollary are outside this
review. No git or remote action was taken.

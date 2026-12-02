# Matching common-neighborhood incidence reduction

**Conditional finite lemma.** Let $G$ be a simple graph of maximum degree at
most $11$ and maximum triangle codegree at most $4$. Suppose that $G$ has no
Tuza edge reduction and, for every edge with four common neighbors, those
neighbors induce a matching. Then every vertex link is one of the $93$ types
exported by this computation. None has a degree-four root with two disjoint
edges in its neighborhood. Exactly five types have degree-four roots with one
neighborhood edge, and any such interface belongs to the $636$ exported
labelled maps.

Here a Tuza edge reduction consists of a nonempty edge set $F$, an
edge-disjoint triangle packing $S$, and an edge set $X$ such that
$|X|\leq 2|S|$, every triangle meeting $F$ meets $X$, and
$E(S)\setminus F\subseteq X$. This is the local certificate used throughout
this computation. The containing proof supplies the reduction principle and
the hypothesis excluding nonmatching four-common-neighbor graphs.

**Formal verification: ⬜ None.** No Lean or Rocq theorem covers this lemma.
The exact enumeration and certificates are checked by ordinary C++ and Python.
An independent agent-assisted implementation has separately regenerated the
full input census, both profile tables, the support failures and both pruning
fixed points. That review is separate from this producer.

This package stops at the $93$ types and $636$ maps. It does not assert that
these types are globally realizable, and it does not by itself prove Tuza's
conjecture for the stated degree bounds. The containing proof applies further
root/triangle consistency and four-center certificates to this boundary.

## Reproduction and interfaces

Use Python 3, a C++20 compiler and nauty's `geng`. From the repository root:

```sh
python3 topics/tuza/book-four-eleven/incidence/verify.py \
  --geng /absolute/path/to/geng --output-dir work/incidence-run
```

The driver compiles the three C++ programs with `-std=c++20 -O3 -Wall -Wextra
-pedantic`, enumerates fresh graph6 inputs, computes both stages, checks
[expected.json](expected.json), and writes:

| File | Meaning |
| --- | --- |
| `component-catalogue.g6` | The 1,113 retained connected link components. |
| `after-two-edge.g6` | The 751 types after the two-edge stage. |
| `types.g6` | The final 93 graph6 types, preserving their vertex labels. |
| `one-edge-maps.tsv` | The 636 surviving one-edge interface maps. |
| `verification.json` | Counts and SHA-256 hashes of sources, inputs and intermediate tables. |

Generated profile tables are temporary; no intermediate dataset is needed
from the development workspace. The graph generator used for the recorded run
was built from nauty revision
`30199e042566a365834ae8979cd71ea1d74f0e2d` in
[lonnen/nauty](https://github.com/lonnen/nauty/tree/30199e042566a365834ae8979cd71ea1d74f0e2d),
using `./configure --enable-tls` and `make geng`. Its binary hash is recorded in
[recorded-run.json](recorded-run.json). A different correct nauty build may
produce different graph6 representatives or ordering; counts are invariant,
while the exported labels and hashes belong to the actual run.

For an imported call, use `verify.run(geng, output_dir, cxx="c++")`. The
optional `catalogue=path` input, or CLI `--catalogue path`, replays the two
incidence stages from an existing catalogue. That mode explicitly records
`"mode": "cached"` and does not recheck the input generator's completeness.

Each map has five tab-separated fields:

```text
left_graph6  left_root  right_graph6  right_root  permutation
```

For each root, order its four actual neighbor labels increasingly. The digit
`permutation[i]` is the index of the right neighbor identified with left
neighbor $i$. Each unordered root pair is stored once. Use the inverse
permutation when traversing a row in reverse. In particular these coordinates
are actual ascending graph6 labels; the producer's internal rim-first order
has already been converted by `labelled_maps` in [verify.py](verify.py).

## Connected component catalogue

In a graph without a reduction, every edge lies in at least two triangles:
an edge in zero or one triangle has an immediate reduction. Consequently every
component of a vertex link has minimum degree at least two, maximum degree at
most four, and order at most eleven. Such components have order at least
three. The command

```text
geng -q -c -d2 -D4 n, n=3..11
```

enumerates one representative of every possible connected component. It
produces $404{,}515$ graphs.

[component-catalogue.cpp](component-catalogue.cpp) applies the following
necessary filters. For a link vertex of degree four, its neighborhood must
induce a matching by hypothesis. A link edge cannot have three common link
neighbors: together with the cone endpoint these would be four common ambient
neighbors containing a three-edge star. More common link neighbors violate
the maximum triangle codegree. These tests are implemented by
`Graph::matching_cone` in [link.hpp](link.hpp).

Next exclude a link component $L$ whenever there are an edge-disjoint link
triangle packing $T$, a matching $M$ in $L-E(T)$, and a vertex set $Q$ such that

$$
E((L-E(T))-Q)\subseteq M,
\qquad |T|+|Q|\leq |M|.
$$

Indeed, with apex $v$, mark all spokes from $v$ into this component, pack $T$
and the apex triangles based on $M$, and select $E(T)$, the edges of $M$ and
the spokes to $Q$. The selected set has size $3|T|+|M|+|Q|$, at most twice the
packing size. It meets every triangle using a marked spoke, and every spent
edge outside the marked set is selected. Other link components are harmless
because no link edge joins distinct components.

The implementation enumerates all link-triangle packing edge unions, all
sets $Q$, and the largest matching containing the forced edges of the
remaining induced graph. It tests $T=\varnothing$ separately as the ordinary
singleton reduction. The retained catalogue has $1{,}113$ components: $27$ of
order nine, seven of order ten, and $1{,}079$ of order eleven.

This also resolves the component bookkeeping for the next steps. Every
component of any vertex link must survive this same test, so each component
has at least nine vertices. Since the entire link has at most eleven
vertices, it has exactly one component. Thus the later catalogue entries
really are full endpoint links. No arbitrary small component is silently
discarded or substituted for a full link.

## Full-side and core certificates

Consider an edge $uv$ with four common neighbors $C$. Write $A$ for neighbors
of $u$ outside $C\cup\{v\}$ and $B$ for neighbors of $v$ outside
$C\cup\{u\}$. The core consists of $uv$, the eight spokes to $C$, and the
one or two matching edges induced by $C$.

For every rooted side in either stage the program checks that no private
vertex touches both endpoints of a common rim edge. This is an exhaustively
verified property of these retained rooted catalogues; the producer raises an
error if it fails. Thus a triangle of an endpoint link either belongs wholly
to the core or uses a private vertex without a common rim edge. In particular
the two sides do not compete for a packed rim edge.

For the $u$ side, let $D$ contain private-private and private-common edges,
with vertex set $A\cup C$. The program enumerates every triangle packing $T$
in $D$, every matching $M$ of $D-E(T)$, and every $Q\subseteq A$. Let $R$ be
the set of common vertices whose spokes to $u$ must be selected so that every
edge of $D-E(T)-M$ has an endpoint in $Q\cup R$. Any private-private edge
without an endpoint in $Q$ makes that choice invalid.

This side adds the link triangles $T$ and the $u$-triangles based on $M$ to
the packing. It adds $E(T)$, $M$ and the $u$-spokes to $Q$ to the selected
set. The resulting change in selected size minus twice the packing size is

$$
|T|+|Q|-|M|.
$$

The required boundary data are which common spokes $M$ spends and which common
spokes must be selected. [full-side-profiles.cpp](full-side-profiles.cpp)
enumerates all choices directly. Each of its $256$ entries is the least cost
compatible with a prescribed set of core-spent common spokes and a prescribed
set of selected common spokes. A subset-minimum transform permits the side
to spend or require fewer than the supplied masks; complementing the spent
mask enforces disjointness from the core packing. Both private triangles and
triangles with one common vertex and two private vertices are included.

Independently, `core_costs` in [verify.py](verify.py) enumerates every
edge-disjoint triangle packing and every triangle edge cover of the core.
Whenever a packed common rim edge lies outside the marked endpoint stars it
must be selected too. For each boundary state pair it records the minimum
core cost $|X_{\mathrm{core}}|-2|S_{\mathrm{core}}|$.

If the core cost plus the two side costs is nonpositive, the combined objects
give a reduction with all edges at $u$ or $v$ marked. Every packed edge outside
that set was explicitly selected. Every triangle meeting a marked edge is in
the core or an endpoint side, so is covered. Unspecified edges between $A$ and
$B$, or to other vertices, do not create additional triangles through a
marked endpoint spoke. Consequently each positive certificate is valid
regardless of those unseen edges.

## Support pruning and exact result

[pair-supports.cpp](pair-supports.cpp) tests all unordered rooted pairs and all
common-neighbor bijections preserving the matching rim. There are eight
bijections for two edges and four for one edge. A nonpositive certificate
rules out that gluing in an irreducible graph. Otherwise the gluing is retained
as a *permissible support*: failure to find this kind of certificate is not
an obstruction to Tuza's conjecture.

A type is removed if any of its target roots has no support in an active
opposite type. Deletions occur in simultaneous rounds until stable. Types
without target roots are retained. The one-edge stage also carries the
two-edge support requirements; it never treats disappearance of one target
shape as permission to drop the other shape's constraints.

| Stage | Initial types | Rooted types | Literal roots | Bijections | Uncovered bijections | Final types |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Two matching edges | 1,113 | 367 | 613 | 1,505,528 | 28 | 751 |
| One matching edge | 751 | 663 | 3,259 | 21,248,680 | 7,177 | 93 |

The first stage has $5{,}376$ distinct core boundary cost pairs and seven
supported unordered rooted pairs. Its first and only deletion round removes
$362$ types. The five target-bearing survivors are
`H?zVf_{`, `J?Bcv@WNED?`, `J?BeeOwM@k?`, ``J?`eeg{MfO?``, and
``J?`fBpwfCk?``.

The second stage has $2{,}816$ core boundary cost pairs and $2{,}416$ supported
unordered rooted pairs. Its first and only deletion round removes $658$
types. The $93$ survivors have orders nine, ten and eleven in counts $6,3,84$.
Exactly $88$ have no nonempty degree-four matching neighborhoods. The five
remaining types are `HCrfbo{`, ``J?B@eJGK`p?``, `J?B@vC{uEo?`,
`J?BF@w{u@s?`, and `J?Bcv@[MVC?`.
They have $25$ one-edge roots and $636$ labelled support maps. No two-edge
root remains. These are necessary incidence restrictions under the stated
hypotheses, not a realization claim.

The recorded fresh replay reproduced every entry of both earlier independently
reviewed profile tables. Its final $93$ types and $636$ labelled maps matched
the reviewed sets exactly. The source/input hashes and counts are preserved
in [recorded-run.json](recorded-run.json); a new invocation emits its own
verification record rather than trusting the recorded one.

# Independent six-center transfer review

**Verdict: accepted, conditional on the separate 122-type ordinary-site
classification. No transfer gap found.** This is an independent, nonblind,
agent-assisted mathematical and computational review. **Formal verification:
none.** No Lean or Rocq statement is claimed.

The exact local hypothesis is a six-clique in a finite simple graph of maximum
degree at most eleven and book number at most five, with exactly one clique
edge, labeled 01, having no exterior common neighbor. The other fourteen
clique edges have distinct exterior page vertices. The transfer handles every
possible pair of exterior graphs at centers 0 and 1. At the other four centers,
it assumes the separately reviewed singleton step: either the graph already
has a reduction, or that center's rooted site is one of the supplied 122 types.
The transfer review does not independently regenerate that singleton census.

The conclusion is a packing–covering reduction marking all six center stars.
It is a supporting local theorem; it does not by itself establish Tuza for
all degree-eleven, book-five graphs.

## Independent reproduction

From the repository root, with Python 3.10 or later and a C++17 compiler:

```sh
python3 topics/tuza/high-codegree/one-missing-page/review-transfer/verify.py
```

The default replay writes temporary files only and prints its report. Optional
`--output /path/to/result.json` and `--witnesses /path/to/witnesses.json` save
the run record and reconstructed complete graph certificates. `--cxx` chooses
the compiler. The recorded run is in [results.json](results.json), and its
fourteen composed certificates are in [composed-witnesses.json](composed-witnesses.json).

The implementation imports no producer code. Its two data inputs are the
six explicit [core templates](templates.json) and the separately classified
[ordinary sites](ordinary-sites.json). It uses exact integers, the Python
standard library, and its own two C++ programs. It needs no graph generator,
optimization solver, producer profile table, antichain or scratch file.

## Complete affected-site domain

Each central edge already has four common neighbors inside the six-clique.
Thus the book bound permits at most one exterior page for it. Distinctness
implies an exterior vertex sees at most two centers. The exterior neighborhoods
of two centers consequently intersect in their unique page, or are disjoint
for the missing edge 01.

An affected center has four pages and at most two private vertices. An ordinary
center has five pages and at most one private vertex. Pad absent private
vertices by isolated vertices in the exterior graph. For a page vertex, its
spoke already has the opposite center as a common neighbor, so its degree in
this exterior graph is at most four. No other exclusion is needed for the
affected sites.

The replay directly visits all 32,768 simple graph masks on six labeled
vertices. It independently computes the orbits of the four page labels and
two private labels under S4 times S2. There are 1,144 classes before the page
degree bound and 996 after it. The latter contain 29,026 labeled graph masks.
This covers sparse, disconnected and isolated-private cases as well as all
affected octahedral cases. The canonical pair scan therefore leaves no
exceptional affected pair.

## Side interface checked from definitions

At a site let D be its six-vertex padded exterior graph. Its boundary consists
of the page vertices. A boundary state (F,R) gives available page spokes F and
required selected page spokes R. This F is an availability mask; it is not the
global marked-edge set.

Choose an exterior triangle packing A, a matching M in D minus E(A), and a
vertex cover Q of D minus E(A) minus M. Require the page ends of M to belong
to F and require R to be contained in Q. Private spokes are always available.
The side packs A and the center triangles on M, and selects E(A), M and the
spokes to Q. Its contribution to selected size minus twice packing size is

$$
|A|-|M|+|Q|.
$$

The independent [optimizer](profiles.cpp) enumerates matchings first, then all
edge-disjoint exterior triangle packings avoiding their edges. A separate exact
vertex-cover recurrence optimizes Q after imposing R. This differs from the
producer's triangle-first enumeration of matchings and all cover subsets.
The Python checker reconstructs a triangle decomposition of every used A,
checks the matching, checks the full cover obligation, and verifies the score
and both boundary conditions. All 379,904 boundary coordinates have such a
directly checked witness. An isolated padded private vertex is never selected
or used by a side witness, so it can be removed when absent in the actual graph.

For an ordinary site, simultaneous relabeling of five pages takes an ordered
pair (F,R) to another exactly when the three quantities $|F|$, $|R|$ and $|F\cap R|$ agree. Maximizing the independently computed cost over all 122 supplied
ordinary types and all masks in each of these 56 classes gives an upper bound
for any actual ordinary site under any global page labeling. The maximizing
site and a boundary witness are retained for complete-certificate reconstruction.
Each supplied ordinary graph6 link is also reconstructed from its exterior
mask, clique and page edges to check the data's identity.

## Released pages and central packing

For each of the six submitted templates, the replay checks its kept-page set,
its edge-disjoint clique triangle packing, its three-plus-three partition, and
its required selected page spokes. It verifies that no packed clique edge is
also the edge of a kept page triangle.

Packing a kept page triangle spends that page's spoke at both endpoint sites.
Releasing it removes the entire triangle from the packing and makes those
two page spokes available to the respective site matchings. Its clique edge
is also available for the submitted central triangle packing. A released
page still exists in the graph and still creates its central page triangle;
the checker separately requires that triangle to meet the six selected
monochromatic clique edges or a required selected page spoke. Releasing a
page therefore does not discard a cover obligation.

All central triangles meet a monochromatic clique edge. Every triangle with
one center and two exterior vertices is covered by its side construction.
These exhaust the triangles on the six marked stars.

Let C be the six selected clique edges and S0 the kept page triangles together
with the central packing. The global defect is exactly

$$
|C|-2|S_0|+\sum_i\bigl(|A_i|-|M_i|+|Q_i|\bigr).
$$

No cross-site edge is counted twice: exterior neighborhoods meet in at most
one vertex, so their rim-edge sets are disjoint. A local matching uses no page
spoke belonging to a kept page triangle, and private spokes are unspent by
S0. Central and local packings are consequently pairwise edge-disjoint.
Every packed nonstar edge is selected.

The replay derives the six submitted constants and endpoint states itself;
it does not accept the stored scores without checking them. The 24 common
center permutations and the endpoint exchange give 288 transported templates,
whose best costs occur at 71 boundary-state pairs.

## All pairs and complete certificates

The independent [pair scan](check_pairs.cpp) uses no antichain or incidence
pruning. It fixes a canonical affected site at one endpoint, takes every
canonical affected site at the other, and tests all 24 page identifications.
Endpoint exchange makes unordered canonical type pairs sufficient; the
template bank is explicitly closed under that exchange. Simultaneous common
center relabeling fixes any first endpoint at its canonical form and carries
the four ordinary sites along with it. Their symmetric upper envelope remains
valid. Private vertices can be relabeled independently at each site.

All 11,916,144 cases pass with nonpositive defect. The scan uses fourteen of
the available boundary plans. For each selected plan the replay takes an
actual affected pair attaining it, takes worst-attaining actual ordinary
types under their required boundary masks, and assembles a full graph and its
packing and cover. Every one of these fourteen complete certificates passes
direct edge and triangle checks, including maximum degree eleven and book
number five. Padding gives models on 28 vertices; absent private leaves can
be deleted without changing a witness.

Finally, the replay adds every edge between displayed noncenters whose ends
share no center. It checks that the set of triangles on marked stars is
unchanged. Edges with a common center are already specified by that center's
complete site. An undisplayed vertex is adjacent to no center. Thus the
finite certificates extend to every allowed ambient completion.

Deleting the marked and selected edges lets a packing of the residual graph
extend by the constructed packing, and a transversal extend by the selected
edges. This proves the asserted reduction once the separate ordinary-site
classification is supplied.

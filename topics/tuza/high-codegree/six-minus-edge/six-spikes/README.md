# Six exterior pages at a four-clique with two common tips

Consider a finite simple edge-minimal counterexample to Tuza’s packing–covering inequality with maximum degree at most eleven and at most five triangles on each edge. Suppose four pairwise adjacent vertices have two further common neighbors. The two common neighbors are called tips. In this case the following configuration is impossible: every edge among the four centers has a fifth common neighbor outside the six vertices. This package checks that incidence topology. The general conjecture and other incidence topologies have separate records.

A reduction consists of a nonempty packing and at most two selected edges per packed triangle such that each triangle meeting a packed edge meets a selection. After deleting the packed edges, a packing in the resulting subgraph extends by the displayed packing and a cover extends by the selected edges. This contradicts edge-minimality. The finite checks below use this implication. Lean or Rocq coverage is ⬜ None.

## Reproduction

From this directory, run the following command with Python 3.10 or later and a C++20 compiler. An alternative compiler can be supplied using `--cxx`.

```sh
python3 -B check.py
```

The command rebuilds the entire one-center domain and recomputes each required local price. The short decision tables in this folder contain all the remaining inputs. The shared matching and augmented cone primitives in `link.hpp` were copied from the repository’s earlier degree-eleven, book-four incidence verifier. [Pinned source](https://github.com/ProgramComputer/open-math-research/blob/327195fb14c197af738c662704c53ba988726c19/topics/tuza/book-four-eleven/incidence/link.hpp)

## The four known neighborhoods

Write 0 through 3 for the four centers and 4, 5 for the tips. The tips are nonadjacent by the earlier six-clique exclusion. The common neighbors of a center pair already include two other centers and both tips. These four induce five edges. Since each edge lies in at most five four-cliques, its single possible further common neighbor has no edge to these four vertices. In the fully spiked case one such vertex is present per pair. These six vertices are distinct and each meets exactly its two centers among the six core vertices. Number them 6 through 11 in lexicographic order of the corresponding center pair. [Five four-cliques per edge](https://github.com/ProgramComputer/open-math-research/blob/327195fb14c197af738c662704c53ba988726c19/topics/tuza/high-codegree/five-four-cliques/README.md) · [Six-clique exclusion](https://github.com/ProgramComputer/open-math-research/blob/327195fb14c197af738c662704c53ba988726c19/topics/tuza/high-codegree/six-clique-incidence/README.md)

Each center now has eight specified neighbors and may have at most three additional, private neighbors. Each tip–center edge has the three other centers as common neighbors and hence at most two private contacts. At each center index the local spikes in increasing order of their other center. Order the private slots by contact to the first tip only, the second tip only, both, and neither. Isolated slots in the center link may represent padding, since each real spoke lies in at least two triangles. Realizations with two or more private slots in one class allow all their internal edge patterns.

The raw scan enumerates the fifteen freely specified pairs on the three spikes and three private slots. It discards a link vertex of degree one or greater than five, and a vertex whose neighbors span more than five link edges. At a link edge the common neighbors of its endpoints within the link are exactly the common neighbors of the triangle determined by those endpoints and the center. Their number is therefore at most three. Its common link vertices, together with the center, must span at most five edges because the link edge belongs to at most five four-cliques. Finally a matching and its fully paid outer-triangle augmentations give genuine single-center reductions. The remaining 54,596 local codes distinguish the smaller and larger single-tip contact classes. Taking both tip assignments gives 109,192 oriented rows. [Three-common-neighbor theorem](https://github.com/ProgramComputer/open-math-research/blob/327195fb14c197af738c662704c53ba988726c19/topics/tuza/high-codegree/three-common-neighbors/README.md)

## The joins between the four wings

The central templates use the fourteen edges on the six core vertices and the twelve center–spike spokes. They can pack core triangles and spike triangles. Purchases may be any core edges and specified center–spike spokes. The checker recovers a packing from its edge union, checks edge-disjointness, and requires every central triangle meeting a packed edge to be hit by a purchase. Every template starts with a nonempty packing or a nonempty purchase.

A wing consists of its center, the two tips, the three local spikes and the private neighbors. Its five boundary spokes go to the tips and the three spikes. A boundary spoke is **occupied** if the central packing uses it. It is **blocked** if occupied or if it belongs to a missed central triangle. The third bit says whether it is **purchased** centrally. Blocking prevents local reuse. Only an occupied spoke requires the wing to cover additional triangles meeting it. Buying a spoke already covers every triangle on that spoke.

The local price lists every packing whose edges avoid the blocked spokes. Buy every packed rim, meaning an edge away from the center. The remaining obligations consist of every local triangle meeting a local packed edge or an occupied spoke, except triangles already covered by a rim purchase or a central purchase. For any remaining triangle the cover must include one of its three edges. Recursing over the three choices and minimizing gives a cover of attainable size. Subtract twice the number of locally packed triangles to get the price. Outer triangles within the wing may be packed and paid in full.

A packed local spoke through a tip or spike either belongs to a central triangle, covered by the blocking rule, or has its triangle accounted for within the complete center neighborhood. Each unbought packed center–center edge has its entire set of third vertices among the six core vertices and its own spike. An unbought packed center–spike edge has its spike triangle handled centrally and its other triangles handled locally. Any two wings share both tips and their unique mutual spike, but there is no tip–tip or tip–spike edge. Thus local packings in distinct wings have no shared edges. These facts cover every ambient completion, including arbitrary edges between private vertices in different wings and vertices beyond all four neighborhoods. A nonpositive total price therefore gives a reduction.

## Certificate and replay counts

The seven entries of each wing-class key give the two oriented single-tip counts, the double-contact count, and the number of present edges in each of four sets. Those sets are spike–spike, spike–private, private–private, and private–private with both ends contacting at least one tip. The last set is a subset of the preceding one. All 991 realized classes preserve the interchangeability of the three local spike labels. The checker prices each of the 45 used boundary states in all six orientations and takes the largest applicable cost. Every realized price vector is dominated in these coordinates by one of the 279 listed class vectors. Replacing a wing by such an upper bound can only increase the calculated price.

The ternary state of a spoke, together with whether it was purchased, is represented by three masks. The integer code is `((occupied * 32 + blocked) * 32 + purchased)`. Bits 0 and 1 refer to the two tips and bits 2 through 4 to the three spikes. The state table uses the least code over the six simultaneous permutations of the spike bits in all masks. The templates carry the literal core masks, packed spike triangles, purchases at each spike end and the permutation assigning the four resulting local states to the four center roles.

The product starts with all 279 candidate vectors in every factor, allowing every ordered quadruple. For a cost split, partition each factor by the actual price on its specified boundary state. Combinations with nonpositive total cost give reductions. Every remaining combination must lead to a recorded strict subproduct. Other nodes partition a single factor into two disjoint nonempty sets, or directly require that the four maxima plus the central cost be nonpositive. Ordering group identifiers within a node preserves every case because all permutations of the four centers extend over the six pair-specific spikes. The six orientations in each local upper bound account for the resulting relabeling of the spikes in that wing.

| Checked item | Count |
| --- | ---: |
| Raw center neighborhoods | 54,596 |
| Oriented rows | 109,192 |
| Classes and listed dominating vectors | 991 and 279 |
| Used local states and oriented central templates | 45 and 181 |
| Cost splits | 605 |
| Binary partitions | 402 |
| Direct terminal bounds | 320 |
| Residual products | 0 |

An independent agent-assisted reviewer reconstructed the graphs and checked the local prices with a separate rim-matching and minimum-vertex-cover calculation and replayed every decision. The complete product proof uses the full Cartesian product after domination. It needs no additional cap on the combined tip contacts.

# One through five exterior spikes

The four shared centers of the six-vertex core form a clique. A *spike* is the fifth common neighbor of one of their six pairs. The two tips are nonadjacent. A spike meets only its two centers among the six core vertices. This argument excludes all nine nonempty proper spike graphs on the four centers, up to permutation of the centers. It uses the degree bound eleven, the book bound five and the previously established local bounds of five four-cliques per edge and three common neighbors per triangle. [Combined proof](../proof.md) · [Six-spike transfer](../six-spikes/README.md)

## Reproduction

From this directory, run the following command with Python 3.10 or later and a C++20 compiler. The checker accepts another compiler with `--cxx`. Temporary executables are removed on exit. The only data file is the compressed certificate, containing the actual central packing and purchase masks, local price bounds and product partitions. [Certificate](certificates.json.gz) · [Recorded output](replay.txt)

```sh
python3 -B check.py
```

## Local inequalities

At a center with $s$ incident spikes, its link contains three other centers, both tips and $s$ spike vertices. There are at most $6-s$ further private neighbors. The three other centers supply three triangles through each tip–center edge, leaving room for at most two private contacts to either tip. The checker includes empty slots among those having no tip contacts. It permits every internal edge word. It rejects a link vertex of degree one or greater than five. A degree-zero slot represents padding. The known triangle and four-clique incidence bounds exclude link edges with excessive incidences. Two checked single-center reductions from the earlier incidence package then give the original catalogue of 155,848 raw sites. Both orders of the tips are included. [Regenerated domain](domain.cpp) · [Link geometry](center-link.hpp) · [Earlier matching primitives](../six-spikes/link.hpp)

At each wing, its $2+s$ boundary edges are the two tip spokes followed by the spike spokes in increasing order of the other center. The central template specifies which boundary edges are occupied, blocked and purchased. Occupied edges are blocked. A blocked edge cannot occur in a wing packing. Occupation creates the obligation to cover every local triangle on that edge. An uncovered central triangle only blocks its spokes. The checker enumerates all local packings, buys every packed rim away from the center, and minimizes the additional cost of hitting each remaining local triangle on an occupied or locally packed edge. Each nonempty hitting-set instance branches on the three edges of an uncovered triangle. The price subtracts twice the number of packed wing triangles. [Wing calculation](prices.cpp)

For each required state the checker takes the maximum of its attainable prices over every permutation of the $s$ spike labels. It tests whether one of the listed vectors bounds every required price of that oriented site simultaneously. The vectors are upper bounds and can be used wherever they dominate a raw site. The attached seven-integer keys record the classes used to find them. They give the two oriented single-tip counts, the double-contact count and the numbers of spike–spike, spike–private and private–private edges, followed by the number of private–private edges with both ends in the contacting slots. All keys in the certificate occur in the regenerated domain.

| Spikes at the center | Raw sites | Realized classes | Price vectors | Required states | Oriented sites covered by prices | Oriented sites covered directly |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 33,059 | 206 | 5 | 5 | 66,118 | 0 |
| 1 | 28,816 | 441 | 58 | 4 | 57,576 | 56 |
| 2 | 39,377 | 891 | 245 | 58 | 78,754 | 0 |
| 3 | 54,596 | 991 | 279 | 29 | 109,192 | 0 |

The 56 exceptional orientations represent 28 one-spike sites. In a complete link, number the other three centers 0 through 2, the tips 3 and 4, the spike 5 and the private slots 6 through 10. For each of these sites there is a private vertex $w$ in slot 6, 7 or 8 such that the following reduction works. Pack the cones on rims $(1,2)$, $(0,3)$ and $(4,w)$. Purchase those rims and the spokes to 0, 3 and 4. The rims form a matching and each triangle on an unpurchased packed spoke has either a purchased rim or a purchased spoke. The checker verifies those conditions using the whole link. This gives three packed triangles and six purchased edges at every exception. [Direct literal](single.hpp)

## Central templates and coverage

For each shape, form the fourteen core edges between vertices 0 through 5, omitting the tip pair. The six pair bits in the shape mask follow lexicographic order of the center pairs. Every central witness includes the original packing edge union, the purchased core-edge mask, all additional packed spike triangles and the actual spike spokes purchased at each center. The checker reconstructs the original packing, adds the indicated spike triangles and verifies that every central triangle meeting the packing hits a purchase. The masks on the center spokes then determine the four wing states. The recorded reordering of these states must be an automorphism of that specific spike graph. The local price covers unknown labelings of the incident spikes in each wing.

All packed rims outside the center stars have been purchased. Spokes in the central packing impose cover obligations in their respective complete wings. Central triangles missed by the purchases use blocked spokes and therefore avoid all further packing edges. Local packings at distinct centers do not share an edge, because their common tips are independent and their shared pair spike, when present, meets neither tip. A nonpositive sum of the central cost and the four local costs thus gives a reduction in every ambient completion. Each central witness has a nonempty packing or purchase, which ensures that a successful reduction has a nonempty total packing.

The root of each product contains all listed price vectors in the correct degree category for each center. A binary node splits one factor into disjoint nonempty subsets. At a cost split all combinations of actual coordinate values with positive total must be represented by a strict child. At a terminal node the sum of the four maxima and the central cost must be nonpositive. The checker follows every child and verifies every witness against the labeled graph. It normalizes a product only under permutations preserving the given spike mask. Finally it exhausts the 64 possible labeled masks to check that all nine nonempty proper shapes are represented.

| Spike mask | Cost splits | Binary splits | Direct terminal bounds | Oriented core witnesses |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 0 | 1 | 1 |
| 3 | 1 | 0 | 1 | 2 |
| 7 | 0 | 0 | 1 | 1 |
| 11 | 25 | 2 | 3 | 22 |
| 12 | 0 | 0 | 1 | 1 |
| 13 | 2 | 0 | 1 | 2 |
| 15 | 5 | 0 | 1 | 6 |
| 30 | 290 | 84 | 65 | 85 |
| 31 | 198 | 81 | 76 | 68 |
| Total | 521 | 167 | 150 | 188 |

The 838-node decision records leave no residual product. A separate agent-assisted review reconstructed the local prices and product decisions. Lean or Rocq coverage is ⬜ None. [Independent review](../review-mixed/README.md) · [Combined verification record](../verification.md)

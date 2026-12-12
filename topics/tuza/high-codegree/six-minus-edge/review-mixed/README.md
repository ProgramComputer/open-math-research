# Independent verification of the nine mixed spike graphs

The nine nonempty, noncomplete graphs on four centers each give a reduction for an induced $K_6$ minus an edge in an edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and book number at most five. I independently rebuilt every rooted link, wing budget, base literal, and reachable product in the nine certificates. This was an agent-assisted review. Lean and Rocq coverage is ⬜ None. [Tuza's original paper](https://doi.org/10.1007/BF01787705) · [Four-cliques per edge](https://github.com/ProgramComputer/open-math-research/pull/521) · [Common neighbors per triangle](https://github.com/ProgramComputer/open-math-research/pull/524)

## Graphs and ambient reductions

The centers are the four degree-five vertices within the six-vertex copy, and the tips are its two nonadjacent vertices. Each center pair already supports four core triangles and five core four-cliques. If there is a fifth triangle, its exterior vertex sees both endpoints. It cannot see either tip or either other center because that would make a sixth four-clique on the pair. Each spike therefore belongs to its own pair, and every other exterior center neighbor is private to a single center. Which center pairs have a spike defines a graph on four labeled vertices. I enumerated all permutations on the four labels and verified that masks 1, 3, 7, 11, 12, 13, 15, 30 and 31 represent all nine mixed isomorphism classes.

A center with $s$ incident spikes has up to $6-s$ private slots. The five core vertices in its link induce $K_5$ minus the tip edge. The incident spikes are attached to the corresponding fellow centers. Each private slot can see either, both or neither tip. Each tip shares at most two exterior vertices with the root because their edge already has three core triangles. I normalized the private slots by these colors, allowed the two tip orientations, and enumerated the fifteen possible pairs among the six exterior slots. A true neighbor of the root has link degree from two to five. A triangle-free edge can be deleted, and for a sole triangle on an edge one can pack it and buy the other two edges. A zero-degree private slot is padding. For a vertex $u$ in the link, the edges in its link neighborhood count four-cliques through its root spoke. For an edge $uv$ in the link, $D=N(u)\cap N(v)$ comprises all the common neighbors of the triangle with the root. The bounds used here give $|D|\le3$ and $|D|+|E(D)|\le5$. The latter counts four-cliques on $uv$ using the root or an adjacent pair in $D$.

I handled one-center cases by removing edge-disjoint rim triangles after packing and purchasing them, selecting root spokes to a set $Q$, and packing cones on a matching of remaining rim edges. Each matched rim is purchased. If the induced graph off $Q$ consists of isolated vertices and isolated edges, match all those isolated edges and extend on $Q$ and the isolated vertices. When $s=1$ I also allow bigger components off $Q$, leaving them wholly unmatched. Matched vertices off $Q$ therefore see only $Q$ or their matched partner in the remaining link. Every successful packing, its cost and all triangles on its unpaid spokes were checked directly on the complete root star. The group search uses only relabelings within a color class. For the spikes, relabel their partner centers at the same time.

| Incident spikes | Raw normalized words | Admissible | Solved at root | Surviving words | Rooted orbits | Price groups |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 327,680 | 134,372 | 101,313 | 33,059 | 2,056 | 206 |
| 1 | 327,680 | 148,817 | 128,829 | 19,988 | 4,441 | 413 |
| 2 | 327,680 | 165,668 | 126,291 | 39,377 | 8,458 | 891 |
| 3 | 294,912 | 160,897 | 106,301 | 54,596 | 7,317 | 991 |

The selective rule contributes 8,828 of the 128,829 reductions at spike degree one. The original singleton domain suffices for the other three spike degrees. The degree-one row is needed by six of the nine mixed shapes.

I computed local wing prices independently. Each wing contains its center, its spikes, both tips and its private vertices. Pack the cone on each edge of a rim matching $M$, and also pack a family $K$ of rim triangles with pairwise disjoint edges unused by $M$. Purchase every packed rim edge. This gives initial price $|K|-|M|$, measured as purchases minus twice the number of packed triangles. The matching must avoid forbidden boundary spokes. To extend the cover, form the graph of unpurchased rims incident to occupied spokes, including the spokes of $M$, and remove rims touching an already purchased boundary spoke. Every remaining edge represents a centered triangle that must be hit. Cover its graph by a minimum vertex cover and purchase the corresponding spokes. Allowing an additional rim for just one such triangle cannot improve this cost since a spoke endpoint would cover it. The independent recurrence for this cover branches on the endpoints of an edge.

For every base literal I enumerated all triangles of the graph with the fourteen core edges and both spokes of each actual spike. I decomposed the claimed packed edges into triangles, checked the spike triangles and all purchases, and derived the boundary requirements from the resulting packing and the triangles missed by the purchases. Every missed base triangle is disjoint from all packed edges. A wing must avoid the packed and missed boundary edges and hit its own triangles on packed base spokes. The two permutations that assign the encoded boundary columns to actual centers must both preserve the spike graph. The checker tests these conditions from the given masks.

Two wings share both tips and may share their one spike. These shared vertices span no edge. Consequently different wings have disjoint edge sets and their packings are compatible. The only possible collisions with the base are its boundary spokes, which were checked. Every unpaid packed edge meets a center. An ambient triangle on such an edge lies in the base or in that center's complete wing. This exhausts third vertices even when degrees at the tips and exterior vertices are unsaturated. Triangles on packed rim edges are covered by those rims. Upon obtaining a nonempty packing and purchases of size at most twice its size, delete the packed edges. The subgraph packing extends by the displayed packing and its cover extends by the purchases, giving the contradiction to edge-minimality.

## Product check

I took maxima over all rooted representatives in the applicable group, both orientations of the tips and every permutation of the incident spike slots. The four files `max-0.tsv` through `max-3.tsv` supply the ordered seven-integer descriptions identifying the representatives referenced by the certificate. They contain no prices, and the checker recomputes costs and tests the required dominance over every raw group. A coordinatewise upper bound that passes a budget proves it for every dominated wing. Independent relabeling of cost coordinates at one center is justified by taking the maximum over all spike-slot permutations. Relabeling the four centers of a product is allowed only by an automorphism of its actual spike topology.

For each visited node I checked its literal's total cost on the full product, or verified every subproduct left over when that literal exceeds the budget. I checked membership and disjointness for binary splits and required strict decrease in cardinality on every recursive call. Every listed node was reachable. All certificates finish exclusively by actual packing and purchase budgets.

| Spike mask | Automorphisms | Checked nodes | Cost splits | Binary splits | Direct leaves |
|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 1 | 0 | 0 | 1 |
| 3 | 2 | 2 | 1 | 0 | 1 |
| 7 | 6 | 1 | 0 | 0 | 1 |
| 11 | 6 | 30 | 25 | 2 | 3 |
| 12 | 8 | 1 | 0 | 0 | 1 |
| 13 | 2 | 3 | 2 | 0 | 1 |
| 15 | 2 | 6 | 5 | 0 | 1 |
| 30 | 8 | 439 | 290 | 84 | 65 |
| 31 | 4 | 355 | 198 | 81 | 76 |

Together with the separately checked empty and complete spike graphs, this accounts for every induced copy of $K_6$ minus an edge under the hypotheses. With the prior six-clique exclusion, two distinct five-cliques cannot share four vertices. If they share exactly three, their common triangle has at least four common neighbors. If they share exactly two, their common edge lies in six triangles. Hence distinct five-cliques meet in at most one vertex. The existence of individual five-cliques and Tuza's full inequality in this class remain separate open questions.

## Reproduction

Run `python3 -B run.py literals`, where that directory holds the nine `mN` directories displayed in the table with `groups.tsv` and `nodes.tsv` in each. These eighteen tables and the local four text files of representative descriptors suffice. The command compiles the two independent C++ programs in a temporary directory and re-enumerates all raw links. I used Python 3.13.5 and Apple Clang 21.0.0. [Replay output](replay.txt)

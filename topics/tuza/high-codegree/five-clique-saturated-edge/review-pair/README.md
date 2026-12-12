# Independent review of the pair-only five-clique reduction

**Verified partial theorem.** Let $C$ be a five-clique in an edge-minimal counterexample to Tuza's inequality with maximum degree at most eleven and book number at most five. Suppose every vertex outside $C$ has at most two neighbors in $C$, and each edge of $C$ has at most one common neighbor outside $C$. Then $C$ is reducible. In particular, if a five-clique occurs in such a counterexample, either an outside vertex sees at least three clique vertices or two outside vertices are common neighbors of the same clique edge. This review was agent-assisted. Lean and Rocq coverage is ⬜ None.

I used the reviewed bounds of five four-cliques through an edge and three common neighbors of a triangle. I also used the preceding exclusion of $K_6$ and induced $K_6$ minus an edge, with its corollary that distinct five-cliques meet in at most one vertex. [Tuza’s original paper](https://doi.org/10.1007/BF01787705) · [Four-clique bound](https://github.com/ProgramComputer/open-math-research/pull/521) · [Common-neighbor bound](https://github.com/ProgramComputer/open-math-research/pull/524)

Call the possible exterior common neighbor of a clique edge its page. Under the hypotheses, the pages of different edges are distinct. If edges $01$ and $02$ have no page, pack $012,034$ and buy $03,04,34,12$. The unpaid packed edges are precisely $01,02$, all their triangles are inside $C$, and the purchases cover every triangle in $C$ because their complement there is bipartite. This handles any two page-free edges sharing a vertex. In every other case the page-free edges form a matching, of size zero, one, or two. The following computation covers these three cases.

## Rooted links from the original graph

Fix a center $v$ in $C$. Its link contains the other four clique vertices, which induce a four-clique. For each of its $s$ incident pages, where $s=3$ or $4$, the corresponding other clique vertex has an edge to that page in the link. Every other exterior link vertex is private to $v$. There are seven exterior slots in all, with absent private vertices represented by isolated slots. An edge of the full graph with no triangles can be deleted. For one triangle it belongs to, pack that triangle and buy the other two edges. Thus every actual spoke must have at least two triangles. A page has at least its one prescribed neighbor in the link, so cannot be mistaken for padding.

I enumerated the $2^{21}$ graphs on the seven slots for each $s$. I formed each orbit directly under all permutations of the $s$ page labels and $7-s$ private labels. Page permutations relabel their corresponding clique vertices simultaneously. I checked the complete link degrees, the number of four-cliques through each spoke and the two bounds on each link edge $uv$ with common-neighbor set $D$. The triangle on $u,v$ and the root gives $|D|\le3$. Four-cliques on $uv$ through the root or through two adjacent vertices of $D$ give $|D|+|E(D)|\le5$. Any two four-cliques in the link must be disjoint, since the corresponding five-cliques both contain the root.

For each surviving graph I tested one-center reductions by an explicit enumeration of packed rim triangles and the matching whose cones are packed at the root. Every packed rim is purchased. Remaining centered triangles requiring coverage correspond to unpaid rims incident to a matching endpoint. Purchasing a spoke at each endpoint in a minimum vertex cover of this graph suffices. Its exact cost can be obtained by branching on the endpoints of a remaining edge. A nonempty packing for which purchases cost at most twice its size is already a valid reduction in every completion, since only root spokes can be packed and unpaid.

| Incident pages | Raw orbits | Admissible | Solved at root | Retained |
|---:|---:|---:|---:|---:|
| 3 | 20,364 | 7,412 | 7,244 | 168 |
| 4 | 20,364 | 7,556 | 7,107 | 449 |

## Wing prices with prescribed spokes

A wing contains one center and its seven exterior slots. Its boundary consists of the center-to-page spokes. Some of these are occupied by the base packing and some are already purchased. Their intersection is allowed. I evaluated prices by fixing all purchased wing spokes first. This calculation uses a matching on an explicit set of eligible vertices.

Choose a family of edge-disjoint rim triangles to pack and purchase, remove their edges for the remainder of the calculation, and call their number $h$. Choose a set $Q$ of purchased spokes containing all prepaid spokes. In the induced graph on the leaves outside $Q$, an edge incident to an occupied spoke would leave that centered triangle uncovered, since its endpoints are unpaid and it cannot be a matching edge. Discard this choice. Match each isolated edge in that induced graph, and add a maximum matching on the purchased vertices and the isolated vertices, with all occupied vertices excluded. Let $m$ be the total matching size. Pack its cones and purchase the matched rims. For a matched unpaid vertex, the only possible unpaid neighbor is its matched partner and their rim is purchased. For an occupied unpaid vertex there are no unpaid neighbors left. The resulting charge is the number of newly purchased spokes plus $h-m$.

This gives a sufficient budget for each scope. It also yields the optimal budget with the stipulated purchase of all packed rims. Any additional rim bought for one centered triangle can be replaced by one of its endpoint spokes when computing this budget. Among unpaid vertices a positively matched endpoint can have only an isolated matched partner or no remaining neighbors at all. Therefore the stated matching rule includes an optimal matching. A padded private spoke can be omitted from $Q$ without increasing the cost. All actual scopes refer only to genuine boundary spokes.

I recomputed every one of the 256 tabulated columns for each of the 617 surviving representatives and compared the numeric outputs with the producer’s separate recurrence. All entries matched. Only scopes on genuine pages enter the product proof.

## From the five budgets to one ambient reduction

For each of the 13 base literals, the independent checker builds the auxiliary graph on $C$ and its pages using only clique edges and prescribed page spokes. It decomposes the claimed packing of clique edges into triangles, adds the specified page triangles and checks all purchases and all intersections directly. Every auxiliary triangle is hit. The occupied and prepaid spokes in the five wings are projected from the actual packing and purchases. Extra edges between pages are permitted by the ambient argument.

Distinct wings meet in their shared page vertex if it exists and otherwise are disjoint. They have no shared edges. Occupied spokes exclude collisions with the base. Every unpaid packed edge meets a center. The triangles on a packed clique edge are exactly its core and page triangles. A triangle on another unpaid edge incident to a center is in that center's wing or is a prescribed page triangle. This accounts for any third vertex in the ambient graph. Removing the packed edges gives a proper subgraph whose packing extends by all the packed triangles and whose cover extends by all purchases.

The independent product procedure uses the six, five or two actual templates for its page mask. In each wing it evaluates the templates at every surviving rooted orbit and every assignment of the page slots to their clique partners. For each possible wing this gives one vector of costs with one coordinate per template. Start with the vector of the base charges and add all possible wing vectors successively. At each stage I keep the coordinatewise maximal sums. Any sum discarded is dominated by a retained one for every possible remaining addition, so this checks the complete ordered product. The maximum, over the final sums, of their least template cost is zero in each case.

| Missing pages | Templates | Terminal maximal sums | Worst minimum charge |
|---|---:|---:|---:|
| None | 6 | 27 | 0 |
| One | 5 | 8 | 0 |
| Two disjoint | 2 | 2 | 0 |

The calculation starts directly from all oriented surviving roots. The producer’s full-template reduction to 67 four-page price rows is unnecessary for this replay.

Run `python3 -B run.py` in this directory with a C++20 compiler. The only certificate data file is `literals.tsv`. Its fields give the page mask, producer template ID, packed clique-edge mask, purchased clique-edge mask, packed page mask and five purchased page-spoke masks. The checker reconstructs the actual base graph without using the ID. I used Apple Clang 21.0.0 and Python 3.13.5. [Replay output](replay.txt)

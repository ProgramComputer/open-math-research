# Independent proof and replay for the zero-spike case

**Result.** In an edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and book number at most five, consider a copy of $K_6$ missing one edge. Label the four vertices of degree five in this copy $0,1,2,3$ and the two nonadjacent tips $4,5$. At least one of the six edges among $0,1,2,3$ has a common neighbor outside the copy. The project’s bounds of five four-cliques per edge and three common neighbors per triangle are used below. This independent agent-assisted review establishes the zero-spike exclusion. The positive-spike cases and the full conjecture are separate. Lean and Rocq coverage is ⬜ None. [Tuza’s conjecture](https://doi.org/10.1007/BF01787705) · [Four-clique bound](https://github.com/ProgramComputer/open-math-research/pull/521) · [Triangle bound](https://github.com/ProgramComputer/open-math-research/pull/524)

## Rooted links

Suppose all six center–center edges have no exterior common neighbor. The exterior neighbors of any one center then belong to that center alone, and there are at most six of them. Each center–tip edge has three core triangles, leaving at most two private contacts. Each tip has four core neighbors and at most seven private contacts in all wings together.

In the complete link at a center, the five core neighbors induce $K_5$ minus the tip edge. Six private slots have contact colors $0,1,2,3$, indicating neither tip, only 4, only 5, or both. An isolated slot is padding. A genuine private spoke in a minimal counterexample is in at least two triangles, since a triangle-free edge can be deleted, and for a unique triangle one can pack it and purchase its other two edges. Once the color counts are fixed, all fifteen private–private pairs are free. I took both orientations of the tips and enumerated all 458,752 words. Swaps of consecutive slots of equal color generate the symmetry group used in the census.

For the link $L$, each genuine vertex $v$ has degree between two and five in $L$. Edges on $N_L(v)$ count four-cliques on the center–$v$ spoke. For a link edge $uv$, put $D=N_L(u)\cap N_L(v)$. The common neighbors of the triangle formed by the center, $u$, and $v$ are exactly $D$, so the three-common-neighbor theorem gives $|D|\leq3$. The edge $uv$ lies in at least $|D|+|E(L[D])|$ four-cliques, counting those with the center and those from adjacent pairs in $D$. These are necessary filters. Unknown adjacencies elsewhere may rule out further words.

## Single-center reductions

First pack any collection of edge-disjoint triangles within $L$ and purchase all their edges. Delete those rim edges from $L$ for the rest of the construction, and denote the number of those triangles by $r$. Choose a set $Q$ of vertices whose center spokes are purchased. On $L-Q$, take each isolated edge component as a matched pair. Extend this matching by a maximum matching on $Q$ and the isolated vertices of $L-Q$. Cone all $m$ matching edges to the center, and buy those $m$ rims. A matched unpaid spoke has all its remaining link neighbors in $Q$, except possibly for its matched partner whose rim is paid. Any other packed edge is already purchased. Thus the construction gives an ambient reduction whenever it is nonempty and $m\geq |Q|+r$, since its cost is $3r+m+|Q|$ for $m+r$ packed triangles.

The earlier single-center rule also required every component of $L-Q$ to be a singleton or an isolated edge. Larger components may be ignored if their vertices remain unmatched. I reconstructed each successful packing and transversal and checked its budget, all claimed edges, edge-disjointness, and every unpaid packed spoke in the complete star.

| Stage | Oriented words |
|---|---:|
| Pass the degree, book and four-clique filters | 190,005 |
| Reduce by the earlier rule | 143,703 |
| Reduce by allowing unmatched larger components | 27,960 |
| Remain after both reductions | 18,342 |

The remaining words form 1,874 orbits under color-preserving private permutations. Restricting the earlier rule’s survivors to the producer’s convention that at most as many slots touch only tip 4 as touch only tip 5 gives its exact count of 33,059.

## Two core templates

Both templates select the same six core edges

$$
X=\{01,04,05,14,15,23\}.
$$

Every core triangle meets $X$. The first packing consists of $015,024,123$. The second consists of $024,035,125,134$. Each is edge-disjoint. The core cost minus twice the packing size is zero for the first and $-2$ for the second.

A wing consists of its center, the two tips and its private neighbors. Let $b$ be the two-bit mask of occupied center–tip spokes and $f$ the mask of those purchased by the core. A wing packing avoids the spokes in $b$. Buy all its packed edges not meeting the center. Also hit every wing triangle that uses a packed edge or a spoke in $b$, counting spokes in $f$ as already paid. I enumerated all wing packings and branched on the three sides of a remaining unhit triangle to obtain a witness for every stated cost. The program verifies the selected edges, the packing, and the transversal inequalities for every wing and every boundary entry. Only seven prices, indexed by $4b+f$, enter the two templates.

An unpaid packed center–center edge has no exterior triangle by hypothesis. Every triangle on an occupied center–tip spoke lies in the core or in that center’s complete wing. Every unpaid packed center–private spoke sees precisely its named link. The packings in distinct wings are edge-disjoint, and the occupied-spoke masks prevent an overlap with the core. Adding the four wing costs to the core cost therefore proves a reduction whenever the sum is at most zero.

A profile consists of the seven costs followed by the negatives of the two private contact counts. Larger coordinates give weaker cost upper bounds and weaker degree obstructions. Of the 35 distinct projected profiles, the following five dominate all the others.

| Profile | Key 0 | 4 | 7 | 8 | 11 | 12 | 15 | Lower bound for contacts |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| A | 0 | 1 | 0 | 1 | 0 | 1 | 0 | $(1,1)$ |
| B | 0 | 1 | 0 | 0 | 0 | 1 | 0 | $(1,0)$ |
| C | 0 | 0 | 0 | 1 | 0 | 1 | 0 | $(0,1)$ |
| D | 0 | 1 | 0 | 1 | 0 | 2 | 0 | $(2,2)$ |
| E | 0 | 0 | 0 | 0 | 0 | 0 | 0 | $(0,0)$ |

For the first template only center 2 can contribute a positive cost. It uses key 4 or 8 according to the orientation of the tips. If any center has type B, C, or E, assign it this role and choose the zero-cost orientation. The remaining types are A and D. In the second template each of the two centers with both spokes purchased incurs key 15, with cost at most zero. If there are two type-A centers, leave their spokes unpurchased and pay at most one each at key 12, within the core allowance of two. Four type-D centers would require eight private contacts at each tip. The only unresolved product is therefore one A and three D.

The lower bounds for both contact totals in this product are seven, so the true counts must equal the lower bounds at every center. For the D centers only one actual price profile is then possible. For the A center there are five. Four of these five have cost at most zero for key 4 or key 8, so the first template applies once more. This leaves exactly two possible canonical private graphs at A and one at D. The standalone checker also tests all 70 unordered products of the five dominating profiles and all five refined choices, using only the two displayed templates.

## Final completions

Number the private slots of each center in the order of their colors and encode the fifteen pairs in lexicographic order from the low bit. The exceptional A graphs have colors $000012$ and pair masks 7166 or 23550. Each D graph has colors $001122$ and mask 15390. Each tip already has all eleven neighbors. Only cross-wing private edges are undecided among displayed vertices. Both tips and the four centers have no other ambient neighbors.

I independently checked the two supplied completion trees against graphs reconstructed from these masks. A node with ordered queries partitions all completions by their first present queried edge, with one additional all-absent child. Each terminal supplies a nonempty packing in the forced graph and purchases forced edges plus the specified conditional edges when present. The whole allowance for conditional purchases is charged. For every unpaid packed edge, I tested all possible third vertices, including one representative for an arbitrary unseen vertex adjacent to private vertices. If a prospective triangle is not covered, the two required sides must be forbidden or already force a degree or book violation. This check uses only the degree and book bounds at this stage.

The two trees have 8 and 20 branch decisions, 15 and 37 literal leaves, and 246 and 561 packed triangles counted across leaves. For a matching packing and transversal, removing the packed edges gives a proper subgraph whose packing extends by the displayed triangles and whose transversal extends by the purchased edges. This contradicts edge-minimality in every completion.

## Reproduction

From this directory, run `python3 -B run.py` with a C++20 compiler on the path. I used Apple Clang 21.0.0 and Python 3.13.5. The command creates its compiled programs and intermediate tables in a temporary directory. Its only inputs outside this directory are the two explicit completion trees.

[Rooted census and single-center witness checker](roots.cpp) · [Wing prices and checker](prices.cpp) · [Two-template product](product.py) · [Completion checker](completion.py) · [First tree](../zero-certificate-0.json) · [Second tree](../zero-certificate-1.json) · [Replay output](replay.txt)

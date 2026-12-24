# Residual triangles and unique decomposition

Use the [pair theorem](../../frontiers/transport/proof.md) and the [shared-edge lemma](../localization/localization.md). In a fixed maximum packing of a finite simple graph, choose any $r$ exceptional owners of type 3. Write $H$ for the graph of their $3r$ edges. For each chosen owner prescribe any one edge. Write $b$ for the minimum number of edges hitting every remaining triangle of $H$. Those triangles necessarily use three different owners, since two edges from one triangle determine it. The prescriptions need not come from the pair algorithm for this definition.

## A uniqueness property with no size limit

**Lemma.** The only decomposition of $H$ into triangles is the given family of owners.

Assume another decomposition. It has the same size, so we may substitute it into the maximum packing. Keep all original units and the original graph $R$ obtained by deleting *all* exceptional edges for the following changes. Take a triangle $abc$ of the new decomposition outside the old one. It is a three-owner demand in the old packing, so by the [distinct-tip argument](../localization/localization.md#all-tips-equal) the old owners on $ab,ac$ have distinct tips $s,t$ outside $abc$.

Replace $abc$ by $abs,act$. These two triangles do not share an edge. We must free $as,at$ at $a$, $bs$ at $b$ and $ct$ at $c$ in the old units. The [local observations](../../frontiers/transport/proof.md#local-facts) apply to these groups. Units through different terminals share no edge, since each pair of terminals belongs to an original type 3 owner. The incident edges at one terminal can be freed by observation 3. These changes use no exceptional edges, so all remaining members of the new decomposition survive. The resulting packing has one extra triangle, impossible.

## The numerical bound

**Theorem.** Every choice of prescriptions has $b\le\lfloor r/2\rfloor$ for $0\le r\le 6$.

For at most two owners there are no demands. For three owners any two intersect in at most one vertex. The only possible demand uses the three distinct pairwise intersections, so $b\le1$.

For the rest we give an exhaustive finite reduction. It uses the incidence system of the owners alone. A vertex is represented by the subset of owners containing it. No pair of owners occurs together at two vertices. Thus every nonsingleton subset occurs at most once, and each owner lies in at most three such subsets. Conversely take any collection of nonsingleton subsets with those restrictions and fill each owner to size three with private vertices. This generates every system up to vertex renaming, with owner labels fixed. The presence of other vertices elsewhere in the ambient graph does not affect $H$.

For each resulting system generate all three-element vertex sets with their three edges in $H$, omitting the owners. Delete every demand using a prescribed edge. The cover cost is zero for an empty list. Otherwise branch on buying each of the three edges of the first surviving demand. For each branch erase all demands hit and add one to the recursive minimum. This exhausts every possibility since any cover buys some edge of that demand.

| Owners | Incidence systems | Prescriptions tested | Cases above the floor |
|---:|---:|---:|---:|
| 3 | 9 | 243 | 0 |
| 4 | 97 | 7,857 | 0 |
| 5 | 2,214 | 538,002 | 120 |

The [first program](test.py) and [independent calculation](../localization/review/trade.py) give this table. Every five-owner exception has two vertices of multiplicity three and four of multiplicity two, with other vertices private. The triples of owners at the first two vertices share exactly one owner because they intersect in at most one and there are only five owners. These two triples and four pairs account for all ten pairs of owners. Thus the four pairs join the two remaining owners on one side to the two on the other in all four ways. Name the high-multiplicity vertices $x,y$ and the four pair vertices $p,q,s,t$ in row order. Four owners are $xpq,xst,yps,yqt$. They can be replaced on the same edges by $ypq,yst,xps,xqt$, contrary to uniqueness.

## Six owners

The [C++ calculation](strong.cpp) generates the same incidence systems. An edge is indexed by its owner and opposite vertex. Only vertices in at least two owners can lie on a demand. The program prunes when the current list already has a cover of size three. If this fails before prescribing anything, it tests for a different decomposition by selecting a remaining edge and trying each demand or owner containing that edge whose full edge set is still available. A successful exact partition must use at least one demand. For the remaining systems it branches on one prescription in each owner and asks whether *some* branch has cost greater than three. Each system is counted only once.

An [independent Python calculation](check_six.py) instead inserts labeled owners in order. Its state is the sorted multiset of incidence masks. Any new triple uses zero to three old vertices with pairwise disjoint masks, since otherwise an edge repeats. The rest are fresh. Every legal system is reached by deleting its last owner and reversing that step. A second decomposition exists exactly when some $j$ edge-disjoint demands use precisely $j$ owners. They then partition the $3j$ edges in those owners. Conversely remove the common triangles of two decompositions. This gives the alternative test in the program. It retains all distinct residual demand sets after each purchase that still cost more than three.

Both calculations partition the 89,105 systems as follows.

| Test in order | Systems |
|---|---:|
| Cost at most three before prescribing | 81,635 |
| Second decomposition among remaining systems | 2,640 |
| Cost at most three after every prescription | 4,470 |
| Remaining | 360 |

The last 360 systems are exactly the orbit under permuting the six owner labels of

$$
015,\quad 024,\quad 036,\quad 123,\quad 147,\quad 567.
$$

Here each digit represents one vertex. The Python check compares the two sets directly. The [six-owner exchange](six.md) rules out this pattern in a maximum packing. This completes the proof.

## Consequence for arbitrarily many owners

Take the pair prescriptions and join two chosen owners whenever they occur in a common surviving three-owner demand. If every connected component has at most six vertices, apply the theorem separately to its owners. A component with $s$ owners costs at most $\lfloor s/2\rfloor$. Every surviving demand occurs in one component, and different components use disjoint owner edges. With $h$ odd components, including isolated owners, this gives $2b\le r-h$. By the [unit rounding bound](rounding.md), Tuza follows when $2m\le h+o$, in particular when all exceptional owners have type 3. No restriction is imposed on the original two-owner interactions. The component condition only concerns surviving three-owner demands.

The result gives no conclusion about a general large connected family of demands. The [seven-owner calculation](strong.log) leaves abstract systems after the uniqueness test. They have not been shown to occur as type 3 owners of a maximum packing.

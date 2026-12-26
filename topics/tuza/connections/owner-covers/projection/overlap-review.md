# Independent review of the overlap theorem

Agent-assisted open review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC. I checked [the proof](overlap.md), [the computation](port-check.py) and [the log](port-check.log) at SHA-256 prefixes `835868fa0be4`, `43193e901e34` and `835300e0adec`, respectively.

**Verdict.** Theorem 12 and Corollary 13 pass. The theorem allows arbitrary overlaps permitted by the original square hypotheses. It still requires the stated partition of $U$ and the independent sets on its additional parts. Neither this criterion nor $\alpha(F)=u/3$ is shown to apply to every maximum exterior packing. The strict cover consequence further requires the support conditions of [Corollary 7](arrays.md#5-the-cover-consequence) and $b>0$. No Lean or Rocq proof is claimed. Tuza's general conjecture remains open.

## Geometry of an overlap

I used [the original packing hypotheses](obstruction.md), [the induced array](arrays.md#2-the-induced-graph-on-twelve-vertices) and [the tree assignment](reserve.md). In particular $P$ is maximum among all packings of edge-disjoint triangles, so the replacements can include square faces.

If two columns of the same array belong to $P$, keep the rows with those two indices. Remove both columns and the other two rows. Consider any square other than the one joining the retained rows. Its row pair has a removed row. Its complementary column pair contains at least one of the two retained row indices, so at least one of its column sides has been freed as well. Those two freed sides and the free diagonal give a face. The five added faces have disjoint edges and replace four packing members, a contradiction.

In each array any two intersecting squares have one common vertex, in their common row. If two such squares are shared by two arrays, that row in the second array uses two distinct column sides of the first. It cannot use a first-array row side because the two arrays represent different components of the packing graph. Two intersecting column sides determine the whole column. All three squares of the second array meeting this row in a side must now belong to the first array, since each contains an edge of the column.

Each other row of the second array has a side in one of those squares. In the square joining any two of the other rows, each of their two disjoint sides meets its own previously identified side. This gives two distinct vertices of the first array. By the induced-array property their edge already lies in one of its six squares. Thus all six squares are shared, making all four second-array rows columns of the first, which is impossible.

Two disjoint shared squares correspond to disjoint row pairs in the second array. A square joining a row of one pair to a row of the other meets both in distinct vertices of the first array. It too would be shared, reducing to the preceding case. This proves that $H$ is simple. Its maximum degree is at most six because each square can contain at most two exceptional resources.

## Compatibility of the local choices

With $L$ independent in $H$, each optimized array has its own six squares and at most one shared square per neighbor. The exits of the triangle groups use an auxiliary multigraph on groups. Its edges now include conflicts on complementary resources of arrays outside $L$. This is necessary because two group owners retained on such a resource would lose a face that the count assumes available. There is no loop, since the two owners would already be linked within their triangle, and distinct owners can have at most one link in $D$.

The reserved sets in the additional parts have no outgoing links or array sides. The cycle and rooted tree choices therefore retain at least $u/3$ owners and leave no doubled resource of these owners outside the optimized arrays. For the detailed check of the coupling see [the review of Theorem 9](extensions-review.md#theorem-9-one-marked-exit-per-tree). Its key hypothesis persists. Internal links of each triangle group remain in $F$, so at most one of its three owners can meet a given optimized array. Each such owner has only one exit. Consequently on the unshared squares of any one optimized array the occupied sides from $U$ are dominated by independent trials of probability $1/3$.

At a shared square the neighbor's two rows already account for both column sides in the original packing. Hence no member of $U$ uses them. The neighbor cannot keep both rows there, since this would require a matching edge incident with an optimized array. For a fixed optimized array, simplicity gives distinct neighbors at distinct shared squares. In the first construction the neighbors are sampled independently and independently of the group assignment. Two of four possible rows avoid the square, and each other row occupies one particular side. In the second construction the fixed occupations are arbitrary subject to at most one side per shared square.

The estimate uses only the expected gain in each array separately. The same neighbor can influence two different optimized arrays. Their gains may be dependent, but the added triangles cannot share edges because every one of their edges lies in a local square. Outside $L$, both rows of a matched array occur together in just its matched square. Thus the two losses of resources in a matched pair cost a single face. No other square outside the optimized arrays loses a face.

## Independent computation

Run the following commands in this directory with Python 3.10 or later, standard library only and assertions enabled. I used Python 3.13.5.

~~~sh
python3 -B port-check.py
python3 -B overlap-review.py
~~~

The first output matched [the recorded seven lines](port-check.log). The [independent replay](overlap-review.py) generated the six four-cliques on ordered pairs of different indices and found 36 edges and 32 triangles. It also verified the five-face replacement for all six column pairs. For each set of blocked column sides it discarded every triangle using a blocked edge. It then maximized the number of remaining triangles with no shared edges by branching on whether to keep a triangle. Subtracting six gives the local gain, since the 32 triangles consist of four rows, four columns and 24 faces.

The replay tested all 64 choices of the shared squares and summed directly over the compatible masks of all twelve positions. Each square can be unshared in four states or shared in three, giving $7^6=117649$ complete cases. Their restrictions to the shared squares give $4^6=4096$ patterns, counting the choice of shared squares.

For a pattern with $d$ shared squares, an unshared assignment with $a$ occupied sides has weight $2^{12-2d-a}/3^{12-2d}$. I averaged the gains with these weights to obtain one conditional mean per pattern. Minimizing the means for fixed $d$ determines $B_d$. For $A_d$, each pattern with $j$ occupied shared sides has weight $2^{d-j}/4^d$ given the set of shared squares. I averaged with these weights before minimizing over choices of that set. Monotonicity in the blocked sides makes these conservative estimates for the actual packing.

The two columns agreed with the proposed numbers in every row. The final column checks the comparison used to combine the constructions.

| $d$ | $A_d$ | $B_d$ | $A_d-(1-d/6)B_d$ |
| ---: | ---: | ---: | ---: |
| 0 | $1510/177147$ | $0$ | $1510/177147$ |
| 1 | $1870/19683$ | $3950/59049$ | $6955/177147$ |
| 2 | $1154/6561$ | $1285/6561$ | $892/19683$ |
| 3 | $188/729$ | $269/729$ | $107/1458$ |
| 4 | $1/3$ | $28/81$ | $53/243$ |
| 5 | $13/32$ | $1/3$ | $101/288$ |
| 6 | $181/384$ | $1/3$ | $181/384$ |

## The two constructions

The [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/mader_gallai_tutteb.pdf#page=1) applies to $H$. For a minimizing $S$ every maximum matching uses exactly $s=|S|$ edges incident with $S$ and exactly $\lfloor |K|/2\rfloor$ edges inside every component $K$ of $H-S$. These counts have separate upper bounds summing to the size of the matching. Hence every vertex of $S$ is matched and no matching edge has both endpoints there.

Optimizing all singletons $B$ of $H-S$ in the first construction leaves a deficit of $s/3$ from the single rows of $S$. Within a nonsingleton component at least one pair provides a surplus of $1/3$, and at most one single row needs such a payment. Thus only the deficit of $S$ needs to be met by the sum of the $A_{d(v)}$ over $B$.

For the second construction the bipartite graph between $B$ and $S$ has maximum degree at most six, and it contains all edges at $B$. After padding both parts to the same size, the total degree deficits agree. Adding edges with repetitions makes a regular bipartite multigraph. In positive degree the incident edge count at a subset of one part forces at least as many neighbors, so [Hall's theorem](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Hall1935.pdf#page=2) supplies a perfect matching. Removing one decreases every degree by one. Restricting the resulting six matchings to the original edges gives each $v\in B$ matching probability $d(v)/6$ under a uniform choice. Empty parts cause no difficulty.

Choose a matching with total unmatched charge at most the mean. If its size is below maximum, its symmetric difference with a larger matching has a path with one more edge of the larger matching. Switching along the path increases the size by one and preserves every previously matched vertex. Since $B_d\ge0$, the unmatched charge cannot increase. The resulting maximum matching gives a surplus of $h/3$, while the number of unmatched vertices outside $B$ is at most the number of nonsingleton components, at most $h-s$. Thus at least $s/3$ is available for the unmatched members of $B$. Their total charge is at most the sum of $(1-d(v)/6)B_{d(v)}$ over $B$. By the table this is at most the sum of $A_{d(v)}$, which is below $s/3$ if the first construction failed.

The combined lower bound is $p+u/3+4c/3=p+b/3$. Maximum cardinality bounds it by $b$, proving the stated estimate.

## Corollary 13

The graph $F$ has maximum degree and clique number at most three. When $\alpha(F)=u/3$, [the partition argument and finite checks](extensions-review.md#exact-partition-and-the-seven-pieces) apply directly to $F$. A vertex of degree three inside one of its pieces has already used all three possible links in $D[U]$. Hence a set of such vertices independent inside that piece remains independent in $D[U]$. Taking the nontriangle pieces as the additional parts proves the required partition condition. This use of the partition theorem has no assumption on the matching slack $g$.

# Allowing arbitrary overlaps of the exceptional arrays

26 December 2026 UTC. Extension for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No formal verification or priority claim. [Independent review](overlap-review.md).

## 1. Statement

Use the notation of [Theorem 1](obstruction.md), [the array construction](arrays.md) and [the tree assignment](reserve.md). Take $H$ to be the graph of exceptional components, joining two when they share a square. The number of its edges, formerly denoted by $z$, can now be arbitrary.

**Theorem 12.** Assume that $U$ has the partition and independent sets of Theorem 9. Then $p\le2b/3$, without the requirement $z=0$.

In particular this holds whenever the graph $F$ on $U$ formed by links from squares that contain no exceptional resource has a triangle factor. If in addition $P$ contains every square side and every exterior triangle edge, [Corollary 7](arrays.md#5-the-cover-consequence) gives $\tau(G)<2b$ for $b>0$.

The proof compares two ways of paying for interactions between arrays. Matching two arrays gives a guaranteed gain above our target. Leaving their neighbors as single rows can give a larger gain in nearby arrays. We use the Tutte–Berge formula to choose where to make the comparison.

## 2. The overlap graph is simple

We include the argument suggested in [the independent review of the array lemma](arrays-review.md#further-observations-from-this-review).

In the twelve-vertex array of one exceptional component, at most one column can be an owner of $P$. Otherwise take two packed columns with indices $k,l$. Remove these two owners and the two rows whose indices are outside $\lbrace k,l\rbrace $. Keep the rows with indices $k,l$. Except for the square on the two retained rows, each square loses at least one row side and at least one column side. This gives five faces to replace four triangles.

No two arrays share two squares. Suppose they share two intersecting squares. The row of the second array containing the common vertex uses two sides of the first array. These are column sides because the row owners of the two arrays differ. Thus this row is an entire column of the first array. Each of the three other rows of the second array has a side in the first array, through the square it shares with this row. The square joining any two of these three other rows contains two distinct vertices of the first array. By [the induced-array property](arrays.md#2-the-induced-graph-on-twelve-vertices) it must belong to the first array as well. Hence all six squares are shared and more than one column is an owner, a contradiction. If the shared squares are disjoint, a third square of the second array meets both and must also belong to the first. This reduces to the preceding case.

Thus $H$ is simple with maximum degree at most six.

## 3. Selecting arrays to optimize

Let $L$ be any independent set in $H$. Only the arrays of $L$ will use the full row-and-column optimization. For the other arrays we use two simpler choices.

* We may keep a single row.
* We may match two neighboring arrays outside $L$, keep both rows on their common square in each and omit that face. Use a matching of such pairs. A pair gains $4-1=3$ above the count of one face per square.

Relative to the target $4/3$ per exceptional component, a single row is short by $1/3$, and each matched pair gives a surplus of $1/3$.

Use the construction of [Theorem 9](reserve.md) with the following change. Mark only the exits on squares of arrays in $L$. Join two triangle groups in the assignment multigraph when they occupy opposite sides of a resource outside the arrays of $L$. This includes resources on squares of other exceptional components. Give a free exit to an owner whose nonmarked exit has no competing owner among the triangle groups. An owner belonging to one of the reserved independent sets cannot compete, since all its edges are used on links inside its own set of the partition.

The multigraph still has no loop. Two owners of the same group already have their internal link, so they cannot also share an exit. Each group still contributes at most one marked exit to any particular array by [Lemma 6](arrays.md#2-the-induced-graph-on-twelve-vertices), since its internal links lie in $F$. The tree assignment thus gives at least $u/3$ retained owners. No resource on the nonmarked part is occupied twice by them. For each array in $L$ the occupied column positions from these owners are stochastically dominated by independent occupations of probability $1/3$, on positions available to such owners. This follows by exactly the singleton coupling of Theorem 9. Make these choices independently of the choices of single rows.

No double occupation arises outside the optimized arrays except at the squares of the matched pairs. Indeed, rows can double their own resource only on the matched square itself. A retained owner from $U$ meeting a row square uses its complementary resource.

At each shared square of an optimized array, the two column sides are the two row sides in its neighbor. Neither side can be occupied by an owner from $U$ because both are already packed by that neighbor in $P$. At most one of these sides is occupied by retained rows. A neighbor giving a uniformly random single row occupies neither side with probability $1/2$ and each individual side with probability $1/4$. Such choices are independent across neighbors because $H$ is simple.

After these occupations are fixed we can optimize in each array of $L$ separately, using the gain $f$ of [Theorem 5](arrays.md#4-finite-calculation-and-conclusion). Its value accounts for all square faces lost in that array. Members of $L$ have disjoint square families, so their decisions cannot conflict.

## 4. Two boundary estimates

Consider an optimized array with $d$ neighbors. In its $6-d$ unshared squares use independent occupations of probability $1/3$ on each of the two column sides, a conservative comparison by monotonicity. Define two quantities by minimizing over choices of the $d$ shared squares.

* $A_d$ is the minimum expectation of $f$ minus $4/3$ if each of the $d$ neighbors supplies an independent uniform single row.
* $B_d$ is the nonnegative part of $4/3$ minus the minimum expectation of $f$ if at each of the $d$ shared squares an arbitrary fixed choice occupies zero or one column side. Here the minimum also ranges over these choices.

The key inequality is

$$
A_d\ge (1-d/6) B_d .
$$

The [direct check](port-check.py) gives the following exact values.

| $d$ | $A_d$ | $B_d$ |
| ---: | ---: | ---: |
| 0 | $1510/177147$ | $0$ |
| 1 | $1870/19683$ | $3950/59049$ |
| 2 | $1154/6561$ | $1285/6561$ |
| 3 | $188/729$ | $269/729$ |
| 4 | $1/3$ | $28/81$ |
| 5 | $13/32$ | $1/3$ |
| 6 | $181/384$ | $1/3$ |

For completeness, the score enumeration uses the same subsets of rows and columns as in Theorem 5. Each square has four occupancy states, namely neither column side occupied, only the first, only the second, or both. An unshared square averages over these four states with weights $(4,2,2,1)/9$. For each choice of $d$ shared squares, enumerate the $3^d$ states with at most one side occupied per shared square. Average with weights $(2,1,1)/4$ on each shared square for the first bound, and take the minimum instead for the second.

Using Python 3.10 or later with assertions enabled, run the following command in this folder. It prints the seven rows of the table as in [the recorded output](port-check.log).

~~~sh
python3 -B port-check.py
~~~

## 5. Choosing between single rows and matched pairs

Let $h$ be the maximum matching size of $H$. By the [Tutte–Berge formula](https://math.mit.edu/~goemans/18433S13/matching-nonbip-notes.pdf#page=1), Theorem 2.1, choose a set $S$ of size $s$ with

$$
h=s+\sum_K\lfloor |K|/2\rfloor,
$$

where $K$ ranges over the components of $H-S$. Write $B$ for the vertices in its singleton components. The set $B$ is independent, with all neighbors in $S$.

Every maximum matching attains equality in the two separate counts of edges meeting $S$ and edges internal to each $K$. In particular each $K$ has a matching of size $\lfloor |K|/2\rfloor$.

**First construction.** Let $L=B$ and give each member of $S$ an independent uniform single row. Inside every nonsingleton component take the indicated matching and give one row to the unmatched vertex if there is one. Each such component meets its target, since it has at least one pair and at most one single row. Therefore this construction attains the total target whenever

$$
\sum_{v\in B} A_{d(v)}\ge s/3,
$$

where $d(v)$ denotes degree in $H$.

**Second construction.** Choose a maximum matching of $H$ so that the sum of $B_{d(v)}$ over unmatched vertices in $B$ is at most

$$
\sum_{v\in B}(1-d(v)/6) B_{d(v)} .
$$

To see that this is possible, decompose the bipartite graph of edges between $B$ and $S$ into six matchings, allowing empty matchings. Pad its two parts to equal size with isolated vertices and add edges, allowing repetitions, until every vertex has degree six. This is possible by joining remaining deficits, which sum to the same amount on both sides. Hall's theorem gives a perfect matching by degree counting, and repetition after removing it gives the decomposition. Restrict each matching to the original edges. In a uniformly chosen matching each $v\in B$ is matched with probability $d(v)/6$. Take a choice no worse than the mean and extend it to maximum cardinality by augmenting paths in $H$, which do not unmatch previously matched vertices.

Take $L$ to consist of the unmatched vertices in $B$ and use the fixed pair choices on the whole matching. Every other unmatched vertex takes one row. There are at most $h-s$ such single rows. Indeed all vertices of $S$ are matched, and each nonsingleton component of $H-S$ has at least one internal matched edge and at most one unmatched vertex. The surplus of the pairs after these payments is at least $s/3$. This covers every deficit at $L$ if the first construction fails, by the displayed inequality of Section 4.

In either case the expected packing size is at least $p+u/3+4c/3=p+b/3$. It cannot exceed $b$, proving $p\le2b/3$. $\square$

## 6. A criterion on $F$ alone

**Corollary 13.** If $\alpha(F)=u/3$, then $p\le 2b/3$.

Indeed $F$ has maximum degree at most three and no four-clique, because it is a subgraph of $D[U]$. Apply [the partition argument of Theorem 10](tight.md#3-the-partition-forced-by-equality) to $F$ itself. Its 3-tight pieces are triangles and pieces of order $3t$ containing $t$ independent vertices of degree three. These vertices already use all three links within the piece in $F$, so they form the required independent sets even in $D[U]$. Theorem 12 applies. $\square$

# Independent review of the four-by-four array bound

Agent-assisted open review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC. I checked [the argument](arrays.md) and [the enumeration](array-check.py) at SHA-256 prefixes `b8c5370630ac` and `16806a344f86`. This review uses the definitions in [the exterior packing theorem](obstruction.md). It needs that theorem's elementary geometry and three-coloring, independently checked [here](obstruction-review.md). It does not require its numerical inequality.

**Verdict.** Theorem 5, Lemma 6 and Corollary 7 pass. The two strictness statements have different scopes. The estimate on $p$ gives $p<2b/3$ when $c>0$ and $p\le2b/3$ when $c=0$. The cover conclusion is strict for **every** $b>0$ under the extra support hypothesis, including $c=0$. The result does not resolve [Tuza's conjecture](https://doi.org/10.1007/BF01787705). No Lean or Rocq verification or priority claim.

## Geometry

Each exceptional component has four pairwise vertex-disjoint owners. Each of their three edges is used in its own square toward a different owner. Thus the twelve labels are distinct, and the four entries of the square on rows $i,j$ are exactly the indicated two-by-two rectangle on the complementary columns. For a fixed column $k$, the entries in the other three rows are pairwise adjacent by three different squares. The third entry lies outside the square containing either pair, so each of the three edges must be a side. This forces all six choices of diagonals.

The exclusion of all other edges is valid. In the case $(i,j),(j,k)$ the witness $(l,k)$ is a diagonal neighbor of $(i,j)$ in the square with rows $i,l$. The entry $(j,k)$ is outside this square and adjacent to the witness. The proposed edge would expose the diagonal. The transposed case has the same obstruction using $(k,l)$ and the square with rows $i,k$. If two entries share neither row nor column and their four indices are not distinct, at least one row index equals the other column index, so the two cases exhaust the possibilities.

In particular **a designated square outside the six can contain at most one array vertex**. Otherwise their edge already belongs to one of the six. Two members meeting the array cannot be adjacent through a square outside the six, since their sides in that square each meet an array edge and are disjoint. This proves Lemma 6. Within $U$ the only possible array edges are column sides. Two used by one owner meet at a vertex, hence have the same column and force the full column triangle.

## Sampling and the estimate

A coloring of $D[U]$ restricts to a proper coloring of $F$. Choose from all three colors in each component, including any empty color class. This gives every owner probability $1/3$. The hypothesis on the components of $F$ guarantees independence for distinct owners meeting the **same** array. Lemma 6 guarantees the hypothesis whenever the components are cliques. Retentions across different arrays can be dependent.

Every square without an exceptional resource still admits a face because no edge of $F$ has both ends retained. For the other squares, no two arrays share a square by the first hypothesis. Edges used by the rows, columns and faces of each array belong to its six squares, so local packings combine without interference. A retained column owner is counted once in the retained subset of $U$. Its occupied edges exclude it from the local additions. A column owner that was discarded may be reinserted as a local choice.

Within a square, each face uses one of the two row sides, one of the two column sides and a diagonal. Every choice of one side of each kind gives a face. The diagonal is free and two faces always intersect in an edge. Thus the loss is exactly one when either opposite pair is occupied, even if both are occupied. This counts losses that occurred before any additions. In particular the gain $f$ can be negative. Assigning independent synthetic occupations to unused column sides only removes feasible choices or increases losses. This proves the direction of the comparison with the five probability laws.

For $j$ complete column owners the number of independent trials after filling vacant positions is $j+3(4-j)=12-2j$. Simultaneous permutations of row and column labels act transitively on the choices of $j$ columns. The smallest expected gain is $237706/177147$, which exceeds $4/3$ by $1510/177147$. Every outcome gives a packing of size at most $b$ by maximal cardinality in the whole graph. Starting with one face per square, adding the retained count and summing the local gains therefore gives

$$
b\ge p+\frac{b-4c}{3}+\frac{237706}{177147}c.
$$

Rearranging yields exactly Theorem 5. This argument uses neither independence across arrays nor the assumption that every position actually has an owner.

## Cover and examples

Under Corollary 7, the packed support contains all three edges of every exterior triangle. A two-coloring of its vertices therefore buys at least one such edge. Each square side belongs to the support, each diagonal lies outside it, and the mean initial cost is $3b/2$. Of the sixteen assignments to one square, six miss no face, eight miss one and two miss four. The last case is repaired by both diagonals. The mean cost is at most $3b/2+3p/4\le2b$. A constant assignment has positive probability and costs $3b$, so if $b>0$ some outcome costs strictly less than $2b$.

Both $j=0$ and $j=1$ occur. In the twelve-vertex graph take the four rows, the first $j$ columns, and a triangle with its own new tip on each remaining column side. These give maximum exterior packings of sizes sixteen and fourteen, respectively. In either graph there is one exceptional component, $F$ is edgeless and the complete support hypothesis holds. The reproduction checks this by enumerating the triangles and computing the packing number.

## Further observations from this review

The following deductions are independent of the claims checked above. They have no separate review.

* **At most one column can belong to the original packing.** If two columns belong, remove them and the two rows with the complementary labels, keeping the two rows labeled by the removed columns. In five of the six squares at least one row side and one column side have just been freed. The only exception is the square whose two rows were both kept. Insert a face in each of the other five squares, gaining one triangle. This argument works even when arrays can share squares. Hence the last three probability laws check extra cases that cannot occur under maximal cardinality.
* **Vacancies are restricted.** If two squares having unused column sides share a row, discard that row and insert both faces using those vacant sides. Thus with no packed column the affected squares use disjoint row pairs. With one packed column $k$, any vacancy must lie in one of the three squares containing $k$. Indeed a square outside those three has rows $k,i$. Discard row $i$ and column $k$. The vacancy gives a face in that square, and the two other squares on row $i$ can now both supply faces. This would gain one. The three squares containing $k$ intersect pairwise in a row, so at most one of them has a vacancy and then only one side is vacant.
* **Distinct exceptional components share at most one square.** Suppose two arrays share two intersecting squares. The row of the second array containing the intersection uses a side in each square, so it must be a whole column of the first. Each of its three neighbors in the second array then has an edge in the first. The square joining any two of those neighbors contains two distinct vertices of the first array. It must also be a square of the first array. This forces another whole column, which was just excluded. If instead two shared squares are disjoint, their row pairs are complementary. Some third square of the second array intersects them both, by taking one row from each pair. It contains two distinct vertices of the first array and is therefore also shared. This reduces to the intersecting case. If the two arrays share a square, they also share no vertices outside that square. Each outside entry is adjacent to some entry of the square. Either it shares a row or a column with one, or the entry on the other two indices is in the square and forms a diagonal with it. A common outside vertex would give an edge to the square in both induced arrays and hence a second common square.
* **Strictness for clique components of $F$ when $c=0$.** Here $D=F$. For $b>0$, retaining one owner from each component and adding all faces gives strictness unless every component has order three. In that case there are $b$ links, so if $p=2b/3$ some square contains two links. Its links belong to different components because they involve four different owners. Keep the two owners on each of these links and one per remaining component. Exactly one face is lost and two extra owners are kept, contradicting maximal cardinality. This does not establish strictness for arbitrary $F$ at $c=0$.

## Reproduction

Use Python 3.10 or later with the standard library and assertions enabled. In this folder run

~~~sh
python3 -B array-check.py
python3 -B arrays-review.py
~~~

Both passed with Python 3.13.5. The [independent script](arrays-review.py) constructs all physical edges and triangles. It found one sealed choice among 64 diagonal assignments preserving the rows. Each of the 30 missing edges would expose a diagonal. The array contains 24 faces, four rows and four columns.

For each of the 4,096 subsets of forbidden column sides, the script finds a maximum packing among the allowed triangles by branching on the retention of a triangle. Subtracting six gives the exact local gain. Every score agrees with the submitted code, and monotonicity holds under each one-side deletion. In increasing order of score from $-2$ through $3$, the pattern counts were $46,524,1267,1856,390,13$.

The script checked all sixteen choices of repeated columns. For each occupied set, a repeated column must be empty or full. The count of successful trials is the number of occupied sides less twice the number of occupied repeated columns. Weighting the patterns directly reproduced all five fractions and the submitted log. For a fixed set of $j$ complete columns the numbers of occupancy patterns on the remaining positions that pass the single-array replacement test were $46,4,0,0,0$. These counts concern a local test. They do not assert that every surviving pattern is globally realizable.

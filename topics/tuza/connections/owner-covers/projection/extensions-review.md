# Independent review of the three sealed-square extensions

Agent-assisted open review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026 UTC.

**Verdict.** Theorems 8, 9 and 10 and Lemma 11 pass under their respective hypotheses. Each of the three theorems gives a sufficient condition for the two-thirds bound on the number of squares. The strict cover conclusion for a nonempty packing requires the extra support assumptions below. Tuza's conjecture remains open. There is no Lean or Rocq verification.

| Material checked | SHA-256 prefix |
| --- | --- |
| [Theorem 8](deletion.md) | `888b19ce1b91` |
| [Theorem 9](reserve.md) | `7619d4244ea4` |
| [Theorem 10 and Lemma 11](tight.md) | `a379ffc33221` |
| [Original finite check](tight-check.py) | `f405145d9f14` |

## Common hypotheses

I used [the definitions and matching construction](obstruction.md) and [the array geometry](arrays.md). The graph is finite and simple. The $p$ designated four-cliques have disjoint edge sets. In each, the two diagonals are opposite edges, and neither belongs to a triangle outside that clique. The packing $P$ has maximum size $b$ among **all** triangle packings, and each of its triangles lies outside the designated cliques. A replacement may use faces of those cliques. A packing of maximum size only among exterior triangles would not suffice.

An owner uses at most one edge per square, necessarily a side. Opposite owners on a square have disjoint vertex sets. A common tip would give an exterior triangle on a diagonal. A second square joining the same two owners would meet the first in two vertices, one from each owner, contrary to edge-disjointness. Thus the graph $D$ of opposite owners is simple and subcubic. A four-clique in $D$ is a whole component. The remaining graph $D[U]$ has clique number at most three.

The four owners in an exceptional component use six resources in six distinct squares. Keeping two owners there doubles only the resource corresponding to that pair. Whenever neither resource of a square is doubled, the two free sides, one from each pair, and their closing diagonal give a face. These facts justify the packing counts even if different squares have a common vertex.

The extensions do not require [the strictness theorem](equality.md). In particular the equality tested in Theorem 10 is $g=0$ for a maximum matching, distinct from equality in $22p\le15b$.

## Theorem 8. Deleting available links

A **maximal** matching suffices here. In an exceptional component, two squares sharing a row cannot both have a vacant complementary side. Removing that row would free one face in each square and increase the packing size. Thus at most two of its six complementary resources have vacancies. Section 2 now states the vacancy condition explicitly, resolving an ambiguity I flagged during review.

An unmatched component offering no available link has at least four fully occupied complementary resources. Their opposite owners must themselves be exceptional, since otherwise they form a link of $D[U]$. Each corresponding square joins this component to a matched one. No such square can serve two unmatched components. This proves $4(c-2h-m)\le z-h$ after extending the deletion set to all unmatched components that offer a link.

The remaining graph $J$ is finite, simple, triangle-free and of maximum degree at most three. The [Heckman–Thomas theorem, authors' copy, p. 1](https://thomas.math.gatech.edu/PAP/514.pdf#page=1) ([Discrete Mathematics 233, 233–237](https://doi.org/10.1016/S0012-365X(00)00242-9)) applies to this degree bound, including disconnected graphs. Their difficult components have a difficult block, a pentagon or the ten-edge subdivision described there. An isolated vertex is itself a block and is not difficult. Hence $5\lambda\le e$. Also $e+m\le2p-6c$, since the exceptional resources cannot carry links of $D[U]$.

For $a=\alpha(J)$, a maximum independent set incurs conflicts only on deleted links. The associated exceptional components are distinct and unmatched. In each one we may choose the two owners on the conflicting square in place of a single owner. The extra owner offsets the one lost face. No other square loses a face in this exchange. Thus $x=b-p-c\ge h+a$.

As an independent algebra check, the entire estimate can be written as a sum of nonnegative terms. Substituting $u=b-4c$ and $p=6c-z+w$ gives

$$
\begin{aligned}
45(2b-3p)={}&210(x-h-a)+30(7a-4u+e+\lambda)\\
&+6(e-5\lambda)+36(2p-6c-m-e)\\
&+9(4m-4c+7h+z)+12(11h-z)+15h+3w.
\end{aligned}
$$

The matching bound $z\le11h$ counts multiplicities. A matched square meets at most five other squares at each of its two endpoints. All terms have the required signs.

## Theorem 9. One marked exit per tree

Here $z=0$. The reserved independent sets $I_i$ in the additional parts have all three links at each selected owner inside $F[V_i]$. Thus none of their members meets an array or conflicts with another part. This is why an exit to an additional part can be treated as free.

In a triangle group each owner has exactly one edge left after its two internal links. No extra link of $F$ can join two owners of the same group. In the multigraph of groups, a directed cycle gives one exit per cycle vertex with no duplicate edge, also for two parallel edges. Off the cycle the chosen edge decreases distance to the cycle, excluding mutual choices. The rooted tree rule has the same property. A tree with no free exit uses $2(n-1)$ of its $3n$ exits on links between groups and has $n+2$ marked exits. This includes an isolated group with three marked exits.

Fix one array. By [Lemma 6](arrays.md#2-the-induced-graph-on-twelve-vertices), at most one owner of each group meets it. Hence the $r$ marked positions of the array in a tree satisfy $r\le n$. The tree chooses a given one with probability $1/(n+2)$ and never chooses two. The probability $r/(n+2)$ of choosing any is at most $1-(2/3)^r$, by $(3/2)^r\ge1+r/2$. Thinning the nonempty outcomes of the independent trials as in the proof, then picking a uniformly random success, gives probability $1/(n+2)$ to each singleton for $r>0$. For $r=0$ the occupied set is empty.

Different trees have disjoint positions and independent choices. Every other position in this array is unoccupied by the selection and can receive a synthetic trial. The coupling therefore gives a subset of the twelve independent successes. The construction needs only the marginal law for this array. Linearity of expectation handles dependence across arrays, and $z=0$ keeps their edge sets disjoint.

The gain decreases weakly when more positions are blocked. My computation below gives expected gain $237706/177147$ for independent positions. Together with at least $u/3$ retained owners and one face per square before array adjustments, this yields $p\le2b/3-1510c/177147$. A triangle factor is sufficient by taking no additional parts.

## Theorem 10. Equality in the matching construction

### Exposing a component of low degree

Here $h$ must be the **maximum** matching size. Suppressing parallel edges preserves both this number and all component orders after vertex deletions. I checked [Goemans, Theorem 2.1, p. 1](https://math.mit.edu/~goemans/18433S13/matching-nonbip-notes.pdf#page=1) and [Schrijver's direct proof, Theorem 1, p. 1](https://homepages.cwi.nl/~lex/files/mader_gallai_tutteb.pdf#page=1) of the Tutte–Berge formula. For a minimizing set $S$, each nonsingleton component $K$ contributes at least $|K|/3$ to the sum of the half-orders rounded down. Thus $c>3h$ gives more than $2|S|$ singleton vertices in $B$.

The alternating search in Lemma 11 uses only edges between $B$ and $S$. A shortest route to a reached vertex in $B$ has no repetitions. A matching edge taken from $B$ toward $S$ would immediately return to the same vertex. Hence the route alternates and has even length, so switching exposes its endpoint without changing the matching size. Every unreached member of $B$ is matched into $S$ outside $N(R)$, since a matching edge from $N(R)$ would reach it. Consequently $|R|\ge |B|-|S|+|N(R)|>2|N(R)|$. Restoring all parallel edges, the degree sum at $R$ is at most $6|N(R)|$. This exposes a component $L$ of degree at most two as claimed.

### Exact partition and the seven pieces

Every independent set in $D[U]$ can be used in [Lemma 2](obstruction.md#2-matching-exceptional-components), so $g=0$ implies $\alpha(D[U])\le u/3$. The reverse inequality follows from the three-coloring. For $u=0$ the partition is empty.

I checked [Dvořák and Lidický, STACS 2017](https://doi.org/10.4230/LIPIcs.STACS.2017.28), [Theorem 1, p. 28:3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.28/LIPIcs.STACS.2017.28.pdf#page=3). It allows disconnected graphs with maximum degree and clique number at most $\Delta$. It assumes a strict upper bound $\alpha<n/\Delta+k$. Both size and independence number add across disjoint copies. Taking 306 copies, $\Delta=3$ and $k=1$ meets the strict hypothesis and deletes fewer than $34\cdot3^2=306$ vertices. Some copy is wholly untouched. Each piece is connected and induced by its part, so the partition restricts to such a copy.

I read [Figure 1(e)–(g) and the definition of tightness, p. 28:2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.28/LIPIcs.STACS.2017.28.pdf#page=2) from the rendered paper. These are six graphs in addition to the triangle. I transcribed their edges into [the independent checker](extensions-check.py) and checked isomorphism to the generated graphs. The lists give the corresponding numeric labels of [the original checker](tight-check.py) in alphabetical order of the independent labels.

| Piece | Correspondence | Edges | Degree-two vertices |
| --- | --- | ---: | ---: |
| Triangle | 0, 1, 2 | 3 | 3 |
| (e) right | 4, 8, 1, 0, 2, 3 | 8 | 2 |
| (e) middle | 1, 2, 3, 0, 4, 6, 7, 5, 8 | 13 | 1 |
| (e) left | 0, 2, 3, 1, 9, 10, 11, 8, 4, 5, 6, 7 | 18 | 0 |
| (f) left | 6, 7, 0, 2, 1, 3, 5, 4, 8 | 13 | 1 |
| (f) right | 6, 7, 0, 2, 1, 3, 5, 4, 8, 9, 10, 11 | 18 | 0 |
| (g) | 0, 6, 7, 3, 1, 8, 11, 5, 2, 10, 9, 4 | 18 | 0 |

For each piece on $3t$ vertices, the independence number was $t$ before deleting an edge and $t+1$ after every individual deletion. Each nontriangle also attained $t$ using only vertices of internal degree three.

### Lifting a deletion and freeing the array

An internal link through $L$ would permit the larger set in its piece. Reinserting the link gives exactly one conflict there. In other nontriangles the degree-three witnesses have no outside links. At most two selected owners in the piece of the deleted link can have an outside link, each with at most one such link. This uses the two-vertex bound for a nontriangle or the witness size two for a triangle.

For **every** set of $s\ge1$ remaining triangle pieces there are at least $3s-2$ available owners. The option attached to a link occurs at most twice and a private option occurs once. Thus the union has size at least $\lceil(3s-2)/2\rceil\ge s$. [Hall, Theorem 1, p. 27](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Hall1935.pdf#page=2) ([1935 article](https://doi.org/10.1112/jlms/s1-10.37.26)) gives distinct options and excludes all further conflicts. Since $L$ is unmatched, the single conflict can be paid for by a second row of $L$. This produces $b+1$ triangles, excluding internal links through $L$.

A degree-three witness now avoids every side of $L$. If two owners of a triangle piece met $L$, their common link would be in a square outside its six squares. The two opposite sides in that square each meet an array edge and so give distinct array vertices. Their edge already lies in the array by the induced graph argument. This contradiction works even for $z>0$. At least two choices per triangle remain, giving Hall's condition again and $u/3$ independent owners avoiding $L$.

After applying the matching construction elsewhere, only the shared squares can have occupied column sides in $L$. There are at most two such squares, each with at most one occupation because a matched square cannot be incident to $L$. At least two columns remain free, and each occupation opposes just one column. Some free column has at most one opposition. Adding that column and one row preserves six faces when there is no opposition. With one opposition, the two rows from that square double a resource precisely where the column already costs a face. Both constructions give eight local triangles in place of seven. This contradicts maximal cardinality and proves $c\le3h$ when $g=0$.

Since $2b-3p=g+3h-c$, a violation requires $1\le g<c-3h$. In particular $c\le3h+1$ suffices for the two-thirds bound.

## Cover consequence and reproduction

As in [Corollary 7](arrays.md#5-the-cover-consequence), the edge set of $P$ must contain every square side and every edge of every exterior triangle. Independent vertex bits buy all packed edges with equal endpoint bits at mean cost $3b/2$ and cover every exterior triangle. The sixteen assignments on one square miss zero, one or four faces with counts six, eight and two. The last two cases cost at most one and two edges respectively. Thus the expected total cost is at most $3b/2+3p/4\le2b$. Constant assignments cost $3b$, forcing some outcome strictly below $2b$ when $b>0$.

Use Python 3.10 or later with assertions enabled in this directory. I ran these checks with Python 3.13.5.

~~~sh
python3 -B tight-check.py
python3 -B array-check.py
python3 -B extensions-check.py
~~~

The first two outputs matched [the piece log](tight-check.log) and [the array log](array-check.log). The independent checker verifies the linear identity on nine basis vectors. It computes independence numbers by branching on whether a vertex is retained, checking all 91 edge deletions.

For the array it generates the 36 physical edges and finds 32 triangles. It blocks every triangle containing an occupied edge and solves the resulting packing problem by joining triangles sharing an edge. The maximum packing size minus six is the gain. For the 4,096 masks the gains from $-2$ through $3$ occurred respectively 46, 524, 1267, 1856, 390 and 13 times. Weighting each mask with $a$ occupied edges by $2^{12-a}/3^{12}$ gave $237706/177147$. All single-position monotonicity checks passed. The program tested the final column construction for all 73 masks of size at most two with distinct occupied squares, including every allowed column and row choice. It also checked all sixteen square bit assignments.

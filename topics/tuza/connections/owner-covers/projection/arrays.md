# A stronger bound from the four-by-four array

26 December 2026 UTC. Extension of [the exterior packing bound](obstruction.md). No Lean or Rocq proof or priority claim. [Independent review](arrays-review.md).

## 1. The bound

Use the notation of [Theorem 1](obstruction.md). Let $F$ be the graph on $U$ retaining just links from squares with **no** exceptional resource. Say a member of $U$ meets an exceptional component if it uses a side of one of the six squares of that component.

**Theorem 5.** Suppose that no square contains exceptional resources from two exceptional components. Suppose also that each connected component of $F$ has at most one member meeting any one exceptional component. Then

$$
p\le \frac{2b}3-\frac{1510}{177147}c .
$$

The second hypothesis is automatic if $F$ is a disjoint union of cliques. In particular it holds when $F$ is a union of triangles together with isolated edges and vertices.

The proof uses both rows and columns of a four-by-four array with blank diagonal. The four original owners are its rows. Its columns provide four more exterior triangles that can compete with the rows or be packed alongside them.

## 2. The induced graph on twelve vertices

Label the owners of an exceptional component by the indices $0,1,2,3$. Label the vertex of owner $i$ opposite its side toward owner $j$ by $(i,j)$, for $j\ne i$. The square joining owners $i,j$ then consists of the vertices in rows $i,j$ and columns $k,l$ for the remaining indices $k,l$.

The two sides not used by the rows join the vertices in each column. Indeed, $(i,k)$ and $(j,k)$ have the common neighbor $(l,k)$ outside the square, so they cannot be opposite on a sealed diagonal. In particular each column forms a triangle. Each diagonal joins vertices with four distinct indices. These squares are edge-disjoint, and each edge within a row, within a column, or between two entries with four distinct indices occurs in one of them.

There are no other edges among the twelve vertices. For an unlisted pair $(i,j),(j,k)$ with $i,j,k$ distinct, let $l$ be the remaining index. Then $(l,k)$ is opposite $(i,j)$ on a sealed diagonal and adjacent to $(j,k)$ in its column. This forbids the pair. For the transposed pair $(i,j),(j,i)$ any vertex $(k,l)$ on the other two indices is adjacent to both entries on sealed diagonals, also forbidding the pair. This exhausts unlisted pairs after interchanging the entries if needed.

**Lemma 6.** Two members of $U$ meeting this exceptional component cannot be adjacent in $F$.

**Proof.** A link in $F$ requires a different square $Q$. The side of $Q$ in either owner meets that owner's side in the array. This puts two distinct array vertices in $Q$ since its two owner sides are disjoint. Their edge lies in an array square by the preceding paragraph. This contradicts edge-disjointness. $\square$

An owner meeting the component can use either one side in the array or all three sides of one column. In fact it cannot use a row edge since the row already belongs to $P$. If it uses two column edges they meet and are therefore in the same column. Their triangle is the entire column.

## 3. Sampling owners and optimizing the array

Give each component of $F$ a proper three-coloring. Independently per component retain a uniformly chosen color. This retains $u/3$ owners in expectation. No square with zero exceptional resources loses its available face, since the retained set is independent in $F$. Within any one array, the occupancy of column sides is independent across different owners, by hypothesis. Each such owner is retained with probability $1/3$.

Condition on this selection. Within each array choose a subset of rows and a subset of columns for additional packing. A column is available only if none of its three sides has been used. The added triangles are pairwise edge-disjoint and disjoint from all retained owners. Choices in different arrays cannot conflict, since their square families are disjoint.

At a square, one face can be added whenever neither resource is occupied twice. Lose one face if either both row sides have been chosen or both column sides have been occupied by retained owners or chosen columns. Optimize the number of rows and columns added minus the number of faces lost. Call the maximum $f$. This includes squares already unusable after retaining the owners.

Empty positions on a column that is not itself an owner need no special rule. We may declare each such position occupied independently with probability $1/3$ when lower-bounding $f$. This only shrinks the list of feasible additions or increases their losses. Thus in the worst case it suffices to check five laws for column-side occupancy. If $j$ columns are owners, their three positions move together in each such column. Every remaining position is a separate independent trial. All trials have success probability $1/3$. Permuting the four indices shows the law of $f$ depends only on $j$.

## 4. Finite calculation and conclusion

The square labeled by the unordered pair $e=\lbrace k,l\rbrace$ uses columns $k,l$ and the complementary rows. Let $O$ be the occupied positions $(e,k)$, where $k\in e$. With $R$ and $C$ the chosen rows and eligible columns, respectively, subtract one from $|R|+|C|$ for every $e$ satisfying at least one of the following conditions.

* Both row indices outside $e$ belong to $R$.
* For each $k\in e$ we have either $(e,k)\in O$ or $k\in C$.

The maximum over subsets of the four rows and eligible columns gives $f(O)$. For $j=0,1,2,3,4$, the $m=12-2j$ independent trials have $2^m$ outcomes. A fixed outcome with $a$ occupied trials has weight $2^{m-a}/3^m$. The [direct enumeration](array-check.py) gives these expectations.

| $j$ | Expected $f$ |
| ---: | ---: |
| 0 | $237706/177147$ |
| 1 | $3136/2187$ |
| 2 | $9886/6561$ |
| 3 | $376/243$ |
| 4 | $14/9$ |

With Python 3.10 or later and assertions enabled, run the following from this directory. It prints the five fractions in the [recorded output](array-check.log).

~~~sh
python3 -B array-check.py
~~~

Thus $b\ge p+u/3+237706c/177147$ by taking the expectation of the constructed packing. Since $b=u+4c$, this is the claimed bound. $\square$

## 5. The cover consequence

**Corollary 7.** In the setting of Theorem 5, suppose additionally that the edge set of $P$ contains all square sides and all edges of all exterior triangles. Then $\tau(G)\le2b$, with strict inequality if $b>0$.

Give the vertices independent fair bits. Buy all edges of $P$ whose endpoint bits agree. This covers every exterior triangle at expected cost $3b/2$.

The remaining cost per square is at most $3/4$ in expectation. Half of its bit assignments have a unique minority vertex and miss exactly one face, repairable by one edge. Two of the sixteen assignments alternate along the square and miss all four faces, repairable by both diagonals. No other assignment misses a face. No independence between different squares is needed. Thus the mean cost is at most $3b/2+3p/4\le2b$. At the constant assignment it is $3b>2b$ for $b>0$, so some assignment costs strictly less than $2b$.

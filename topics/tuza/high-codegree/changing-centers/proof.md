# A three-center reduction at the fixed-center obstruction

A packing $S$ consists of edge-disjoint triangles. Let $X$ be a set of selected edges and $M$ a nonempty set of marked edges. A reduction requires that $|X|\le 2|S|$, every packed edge belongs to $X\cup M$, and every triangle through a mark meets $X$. Delete $X\cup M$. A packing in the remaining graph extends by $S$, and a triangle transversal in it extends by $X$. Consequently Tuza’s inequality in the remaining graph implies it in the original graph. [Tuza’s conjecture](https://doi.org/10.1007/BF01787705)

Use the vertex labels of the [fixed-center construction](../fixed-center-obstruction/graph.py). Require both induced closed neighborhoods of $0$ and $1$ to agree with that construction under a single consistent labelling. Their common neighbors are $2,3,4,5,6$. Their respective private neighbors are $7,\ldots,11$ and $12,\ldots,16$. An edge between private vertices from opposite sides is unrestricted.

The pivot $2$ has nine forced neighbors $0,1,6,8,9,10,12,13,14$. Write $k$ for the number of additional neighbors and label them consecutively from $17$. The degree bound gives $0\le k\le2$. A new neighbor is adjacent to neither original center, since both original neighborhoods are prescribed. For every edge $2v$, the degree of $v$ in the link of $2$ is the number of triangles on $2v$. If that degree is zero, mark $2v$ and use the empty packing and selection. If it is one, mark $2v$, pack its one triangle and select the other two edges. We can therefore assume that every degree in this link lies between two and five.

All undecided edges in the link are among the following.

- Each pair in $\{8,9,10\}\times\{12,13,14\}$.
- The edges joining any new neighbor to one of $6,8,9,10,12,13,14$.
- The edge between the two new neighbors when $k=2$.

The maximal graph used by the verifier consists of the forced edges and these optional edges. Every triangle in $G$ meeting a marked edge at $0$, $1$ or $2$ is represented in that graph. Indeed, its other two vertices belong to the marked center’s neighborhood. Their mutual edge is either prescribed or one of the optional edges just listed. Other edges of $G$ may be present freely.

For each $k$, a certificate lists $S$ and $X$. Put $M=E(S)\setminus X$. The verifier checks that the packing is edge-disjoint, that $M$ is nonempty and restricted to the three stars, and that the budget holds. The optional edges used by $S$ or $X$ must be present. For every triangle of the maximal graph that meets $M$ and avoids $X$, the checker requires its unique optional edge to be absent. It checks uniqueness directly. When these presence and absence conditions hold, the certificate is valid in $G$.

The following finite counts are reproduced by the [checker](verify.py). New vertices are labelled, and no quotient by exchanging them is used.

| Additional neighbors | Link assignments with degrees two through five | Different certificate conditions |
|---:|---:|---:|
| 0 | 400 | 18 |
| 1 | 23,792 | 210 |
| 2 | 1,922,465 | 2,035 |

In each row, the union of the certificate conditions contains every admissible assignment. The checker tests that containment by indexing all binary edge assignments and computing the set difference exactly. Together with the cases of a spoke in at most one triangle, this supplies a reduction for every completion.

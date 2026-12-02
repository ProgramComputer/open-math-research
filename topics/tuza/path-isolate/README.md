# Adjacent edges among four common neighbors force a reduction

Let $G$ be a finite simple graph of maximum degree at most eleven, with every edge in at most four triangles. Suppose an edge has four common neighbors inducing a three-vertex path and an isolated vertex. Then $G$ admits an edge reduction. Combined with the [earlier exclusions](../README.md), this implies that the common neighbors of every edge in four triangles induce a matching, possibly empty, in an edge-minimal counterexample under the stated bounds.

**Formal verification is ⬜ None.** The proof uses exact finite calculations and the ambient implications below. The underlying packing–covering inequality is due to [Tuza](https://doi.org/10.1007/BF01787705), the edge reduction is due to [Puleo](https://doi.org/10.1016/j.ejc.2015.03.006), and the bounded-degree endpoint approach follows [Kandasamy, §§3–4](https://arxiv.org/html/2610.15269v1#S3.SS3).

## Why the two endpoint tests can be iterated

Assume $G$ has no edge reduction. Every edge has codegree at least two. The [three-edge and denser exclusions](../README.md#reviewed-reductions) give at most two edges on the common neighbors of any edge of codegree four. Call an edge *of path type* when those neighbors induce $P_3\cup K_1$.

For a path-type edge $xy$, take the component $L$ of $G[N(x)]$ containing $y$. It contains the four neighbors of $y$ in this link, which are exactly the common neighbors of $xy$. Each vertex of $L$ has link degree between two and four, and $5\le |L|\le11$. For any other vertex $r$ of $L$, the component at $x$ containing $r$ is the same $L$. In particular every path-type root $r$ in $L$ demands an actual opposite endpoint component at $r$. This fact lets a failed two-endpoint test constrain *other* edges at the same vertex.

## Complete component catalogue

From every connected simple graph in this order and degree range retain the graphs with a path-type root. Two necessary exclusions follow from the cone on the link. If a link vertex has degree four, its neighbor set spans at most two edges. If a link edge has at least three common neighbors in the link, those neighbors and the endpoint $x$ already exhibit at least three edges on common neighbors of the link edge, or exhibit codegree above four.

There is also a direct one-center reduction. Choose a triangle packing $A$ inside $L$, a matching $M$ in $L-E(A)$, and a set $Q$ meeting every edge of $L-E(A)-M$. Pack $A$ and the triangles obtained by joining $x$ to $M$. Select $E(A)$, $M$, and the spokes to $Q$. Every triangle on a spoke from $x$ into $L$ is covered, and each packed edge outside these spokes is selected. Hence $|A|+|Q|\le|M|$ gives an edge reduction. The [catalogue program](link-catalogue.cpp) removes a component when such a witness exists. For each $A,Q$, edges outside $Q$ in the residual graph must form a matching. If they do, a maximum matching on the remaining vertices completes the forced edges. Other link components at $x$ do not affect this reasoning.

The resulting catalogue has 1,743 component types. They have 4,593 path-type roots, each with two choices for ordering the ends of the path. The 9,186 labelled roots yield 8,157 distinct encodings of private graphs and their ordered contacts.

## Compatibility across an edge

Label the endpoints $0,1$ and the common vertices $2,3,4,5$, with $23,34$ the only common edges. The two endpoint components have disjoint private sets. In either component remove the opposite endpoint. Separate the two path edges from the side graph $D$, which consists of all private edges and private-to-common contacts.

Given sets $B,L_0$ of common vertices, choose edge-disjoint triangles $A$ in $D$, a matching $M$ in $D-E(A)$ avoiding $B$, and a private set $Q$. Require every residual edge outside $M$ to meet $Q$ or $L_0$. The core packing has already spent spokes to $B$ and its cover selects spokes to $L_0$. Pack $A$ and all triangles on $M$ with the endpoint. Select $E(A)$, $M$ and the spokes to $Q$. The resulting contribution to cover size minus twice packing size is

$$
p(B,L_0)=\min\bigl(|A|+|Q|-|M|\bigr).
$$

Here $D$ contains no edge of the core. A triangle in $D$ is wholly private or uses a single common tip and two private vertices. Additional packing choices involving core edges are unnecessary for a positive result. The [profile checker](profiles.cpp) enumerates the residuals of every such triangle packing. For the remaining matchings and covers it uses the [private matching optimizer](../code/private-matching-cost.hpp), which minimizes a vertex cover by maximum independent set after imposing the compulsory contact vertices.

On the six-vertex core enumerate every edge-disjoint packing $S_0$ and every edge set $X_0$ meeting all triangles on marked spokes and containing every spent edge between common vertices. Mark all spokes into both components. Each core choice supplies boundary masks $(B_i,L_i)$ on its two endpoints. If

$$
|X_0|-2|S_0|+p_0(B_0,L_0)+p_1(B_1,L_1)\le0,
$$

the two sides extend the core to an edge reduction. There are 5,376 distinct boundary pairs after keeping the smallest core cost for each. The driver enumerates all core packings and covers before this compression. Interchanging endpoints is a symmetry of this full collection. The [pair test](pair-support.cpp) leaves 425 unordered pairs of encoded sides without a certificate from this family.

Connect component types across each root where some common-vertex identification survives. Both endpoint orderings of the path were included independently, so agreement of labels includes every graph isomorphism on the four common vertices. Remove a link type if *one* of its path-type roots has no partner whose type is still retained. Any actual component of a reduction-free graph survives every round, by induction on the rounds using its actual opposite components. The successive type counts are

$$
1743,\quad8,\quad6,\quad4.
$$

Every surviving type has order eleven. Each contains exactly two path-type roots, adjacent to each other, and one is the middle common vertex of the other. The exact [graph6 codes](results.json) and all their rooted occurrences are regenerated by the driver.

## Three centers force the final reduction

Start from a path-type edge $01$. Its middle common vertex $2$ is uniquely determined by the induced path. The component at $0$ makes $02$ a path-type edge, and the component at $1$ makes $12$ one as well. The centers consequently form a triangle of path-type edges. The two ends of the original path are adjacent to all three centers. Label these universal leaves $3,4$. Each central edge has one further common neighbor, called its spike. The spikes $5,6,7$ belong to the edges $01,02,12$ respectively. They are distinct and each joins only its two centers. A vertex adjacent to all three centers has already been counted as a universal leaf.

Inspection of the four labelled types, implemented by checking equality of their induced core edge sets, gives the remaining adjacencies. The leaves are independent and see no spikes. At a given center, the edge between its two incident spikes is either absent or present. The last pair-compatibility relation allows three types with that edge absent to pair with each other. The fourth type, which has the edge present, pairs only with itself. Thus the three spikes are either independent or form a triangle. The remaining five vertices in each center's link are private to that center. All pairwise common neighbors of centers are already listed, so these three private sets are disjoint.

Mark the spokes from all three centers. On each side the four boundary tips are the two universal leaves and its two incident spikes. The same price $p(B,L_0)$ gives a side extension, using only its private edges and private-to-tip contacts. On the core check that $X_0$ meets every triangle on a marked edge and contains every spent edge outside the marked stars. When the spikes are independent, one choice suffices for all 125 ordered triples drawn from the five possible side profiles:

$$
S_0=\{015,024,123\},\qquad X_0=\{01,02,12\}.
$$

When the spikes form a triangle there are two different side profiles. Six [explicit core templates](triple-templates.json) together cover all eight ordered triples. The driver checks each template against the actual core triangles and combines its prices independently on each side. Both orders of the other centers and both orders of the leaves were enumerated when generating all side options.

Every ambient triangle on a marked spoke is a triangle at that center and comes from an edge of its complete link. The construction covers all of them, and all packed edges outside the marked spokes are selected. Extra edges between private sets cannot change a center's link. Removing the marked and selected edges therefore extends a cover and packing of the remaining graph with total added cover size at most twice the added packing size. This contradicts the assumption of no edge reduction.

## Reproduction

From the repository root run

```sh
python3 topics/tuza/path-isolate/verify.py --geng /absolute/path/to/geng
```

The [driver](verify.py) builds its three C++20 programs in a temporary directory and compares the full summary with the [recorded result](results.json). The run uses the nauty generator and revision pinned in the [topic verification record](../verification.json). It enumerates `geng -cq -d2 -D4 n` for each order from five through eleven. Its finite completeness depends on this graph generator. All packing and cover decisions use integer arithmetic.

## Independent review

One agent-assisted reviewer reconstructed the endpoint catalogue, verified all 136,428 individual single-center removals, recalculated all 33,272,403 unordered endpoint-side pairs, and reproduced the four surviving types and their allowed pairings. A separate agent-assisted reviewer reconstructed complete packings and covers for all 1,792 labelled three-center configurations (1,728 with independent spikes and 64 with adjacent spikes). Each certificate also passed after adding every edge invisible to the three center links. The two reviews were independent of the producer and non-blind. [Component and pair review](review-pruning/README.md) · [Three-center certificate review](review-triple/README.md)

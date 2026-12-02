# A three-leaf star of common neighbors forces a reduction

Suppose $G$ is a finite simple graph of maximum degree at most eleven, each edge lies in at most four triangles, and the four common neighbors of some edge induce $K_{1,3}$. Then $G$ admits a nonempty edge reduction. Thus this configuration cannot occur in a minimal counterexample to Tuza's inequality within those two bounds.

The proof uses one explicit certificate for a missing exterior contact and four families of core certificates for the other cases. Formal coverage is **⬜ None**.

## The central triangle

Label the endpoints and the star center $0,1,2$ and the leaves $3,4,5$. The core is a triangle whose vertices all join three independent leaves. Every central edge has exactly four common neighbors in the core. An exterior vertex can therefore be adjacent to at most one center. The three private neighborhoods are disjoint.

Suppose $03$ has no exterior common neighbor. With pairs denoting edges and triples denoting triangles, take

$$
F=\{01,02,12,03\},\quad S=\{015,023,124\},\quad X=\{01,05,14,15,23,24\}.
$$

The triangles on $F$ all lie in the core. The three packed triangles are edge-disjoint, $X$ meets every triangle on $F$, and every spent edge outside $F$ is in $X$. Thus $|X|=2|S|$ gives an edge reduction. By symmetry, it remains to consider graphs where all nine center–leaf edges have exterior common neighbors.

At a center $v$ take the component of $G[N(v)]$ containing the other two centers. It contains all three leaves and at most six private vertices. Each leaf has one or two private contacts here because the other two centers are already common neighbors of its edge to $v$. Each private component joins at least one leaf.

Assume $G$ admits no edge reduction. Every edge has codegree at least two, since a unique triangle can be packed with its other two edges selected, and an edge in no triangle can be deleted alone. By the [earlier dense-neighborhood results](../README.md#reviewed-reductions), no four common neighbors span four or more edges. On a side consisting of the core and the private vertices at $v$, the check rejects any observed codegree above four, or a four-vertex common set spanning at least four edges. These observations survive in the ambient graph. For spokes at $v$ it also rejects an observed codegree below two: each retained spoke has its complete common-neighbor set in the specified link component.

## Combining one, two or three sides

Mark a nonempty subset of the three centers. A core packing $S_0$ and core cover $X_0$ must cover all core triangles meeting a marked center and select every spent core edge outside the marked stars. At a marked center record the two sets of leaf spokes spent by $S_0$ and selected by $X_0$. The two sets may overlap.

On this side let $D$ contain the private edges and contacts to the three leaves. Choose a packing $A$ of triangles wholly within the private vertices, and a matching $M$ in $D-E(A)$ that avoids all leaves with spent core spokes. Choose a private set $Q$ so every edge of $D$ lies in $E(A)$ or $M$, meets $Q$, or meets a leaf with its spoke in $X_0$. Extend the packing by $A$ and all triangles at $v$ on $M$. Select $E(A)$, $M$, and the spokes from $v$ to $Q$. The cost contributed to $|X|-2|S|$ equals $|A|+|Q|-|M|$.

These side constructions cannot share a packed edge across centers. Every private vertex belongs to only one side, and spokes at a single center are used at most once by the matching. The core spends no spoke that the side matching uses. Each minimum side cost is attained for the particular boundary values needed by the selected core. A nonpositive sum of core and side costs yields the required reduction.

| Marked centers | Packed core triangles | Selected core edges |
|---|---|---|
| $0,1$ | $015,024,123$ | $12,04,05,13,23,24$ |
| $0,1$ | $024,123$ | $01,23,24,25$ |
| $0,1$ | $024,123$ | $12,04,05,13,23,24$ |
| $0,1,2$ | $012$ | $12,04,05,13,23$ |

The leaves can be permuted simultaneously across all sides. Centers can be permuted as long as their roles in the construction are relabelled as well. For a single marked center the checker takes every core packing and cover satisfying the same conditions. For two or three centers only the displayed families are needed. [Explicit core data](core-families.json)

There are 183,641 admissible side patterns. Single-center certificates resolve 169,410 without private packed triangles and 6,315 further cases with them. For each remaining side, the checker records its minimum cost for each of the 64 combinations of spent and selected leaf spokes. If one vector is coordinatewise smaller than another, it can use any template that works with the larger vector. Among the remaining 7,916 patterns there are 189 maximal vectors. A triple passes if any of its pairs passes. There are 36 unordered pairs that fail the three pair families, and just 36 unordered triples (allowing repetition) whose three pairs all fail. Every such triple passes the last row of the table. [Exact counts](results.json)

Take $F$ to be the spokes from the marked centers into their specified link components. This set contains a central edge. Each triangle using a spoke in $F$ lies in the corresponding center and link component and is covered by $X$. Every spent edge outside $F$ lies in $X$. Deleting $F\cup X$ consequently allows a packing of the smaller graph to be augmented by $S$ and its cover by $X$. Other link components can remain. Edges between private sets cannot appear in a triangle on a marked spoke.

## Finite verification

From the repository root run

```sh
python3 topics/tuza/star/verify.py
```

The [driver](verify.py) generates the private graphs from all labelled graph masks up to order six using the graph-orbit enumeration from the diamond check. It validates the missing-contact certificate, the singleton table, the displayed core families and their relabelings. It compiles the [side checker](side-profiles.cpp) in a temporary directory with a C++20 compiler. Python 3.10 or later is required.

For each set of private packed edges, the checker enumerates the private cover $Q$ and the contact edges of the matching. The residual private edges not meeting $Q$ must be mutually disjoint and must avoid the selected contact endpoints. A maximum matching in the remaining private vertices completes the choice. The checker then takes the minimum over matching contacts allowed by the available leaf spokes and over the covering spokes supplied by the core.

An independent, non-blind agent-assisted review reconstructed the side census by enumerating matchings before covers, then assembled packings and covers for all 36 triples left by the two-center test. Its verdict accepts the local reduction. [Review and reproduction command](../review/star-peer-review.md) · [Independent counts](../review/star-independent-results.json)

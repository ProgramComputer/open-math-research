# A five-clique forces an edge reduction

Let $G$ be a finite simple graph of maximum degree at most eleven, with every edge in at most four triangles. If $G$ contains $K_5$, then $G$ has a nonempty edge reduction. In particular the common neighbors of an edge cannot induce a triangle and an isolated vertex in an edge-minimal counterexample under these degree and triangle bounds.

**Lean or Rocq verification is ⬜ None.** The finite calculation is replayable with Python and a C++20 compiler. The proof uses the [four-cycle](../four-cycle/README.md), [paw](../paw/README.md), and [diamond and clique](../diamond-neighborhood.md) reductions already checked in this investigation. The reduction framework follows [Puleo](https://doi.org/10.1016/j.ejc.2015.03.006) and the endpoint method follows [Kandasamy, §§3–4](https://arxiv.org/html/2610.15269v1#S3.SS3).

## A clique edge with an exterior triangle

Suppose $G$ has no edge reduction. Every edge lies in at least two triangles. An edge in zero triangles can be deleted, and on an edge in one triangle we can pack that triangle and select its other two edges. By the prior reductions the four common neighbors of every edge in four triangles span at most three edges.

Fix a clique on $0,1,2,3,4$. Every clique edge lies in three clique triangles, so it has at most one exterior common neighbor. Call the edge *spiked* if it has such a neighbor. An exterior vertex sees at most two vertices of the clique. If it saw three, the common neighbors of an edge between two of them would contain the triangle on the other three clique vertices and an edge from that triangle to the exterior vertex. Thus different spiked edges have distinct exterior witnesses.

If two unspiked edges share a vertex, relabel them $01,02$. Mark $F=\{01,02\}$, pack $S=\{012,034\}$ and select $X=\{03,04,12,34\}$. All triangles on $F$ are in the clique and meet $X$. Every packed edge outside $F$ belongs to $X$, and $|X|=2|S|$. Thus the unspiked edges form a matching. In particular a spiked edge exists.

Choose any spiked clique edge as $01$ and label its exterior witness $5$. Its common neighbors are $C=\{2,3,4,5\}$. The six-vertex core consists of the clique and edges $05,15$. At each endpoint retain its link component containing the opposite endpoint. It contains all five other core vertices and at most six private vertices. The private sets at the two endpoints are disjoint, since all four common neighbors are already in the core.

For a given endpoint, every contact from a common clique vertex to a private vertex is the unique exterior witness for the corresponding clique edge. The contacts of $2,3,4$ are therefore distinct when present, and at least two are present because the unspiked edges form a matching. The common vertex $5$ admits at most three private contacts because the opposite endpoint is already a common neighbor on its spoke. All these contacts lie in the retained component. Each retained private component has a contact to $C$.

## The two endpoint alternatives

For a side at $v$, write $D$ for the private edges and private-to-common contacts. For a pair of subsets $(B,L)$ of $C$, choose a triangle packing $A$ wholly on private vertices, a matching $M$ of $D-E(A)$ avoiding $B$, and a set $Q$ of private vertices. Every edge of $D$ must lie in $E(A)$ or in $M$, meet $Q$, or meet $L$. Pack $A$ and the triangles obtained by joining $v$ to $M$. Select $E(A)$, the edges of $M$, and the spokes to $Q$. Given that the core cover already selects the spokes to $L$, this covers each private-side triangle at $v$. Its contribution to cover size minus twice packing size is

$$
|A|+|Q|-|M|.
$$

Write $p(B,L)$ for its minimum. The following two alternatives suffice.

1. In the five-vertex core of the link at $v$, choose a matching $M_0$ and a vertex cover $Q_0$ of the edges outside $M_0$. If $|Q_0|-|M_0|+p(V(M_0)\cap C,Q_0\cap C)\le0$, mark the spokes into this component. Each edge of $M_0$ forms a triangle with $v$. Select those matching edges and the spokes to $Q_0$, then take the chosen side extension.
2. If the first alternative fails, the exact computation below gives $p(\{4\},\varnothing)\le0$. The label $4$ is fixed on both sides. If both sides need this alternative, mark the endpoint spokes into both components. On the core pack $014,234$ and select $01,23,24,34$. Every core triangle on a marked edge meets this selection. The only spent common spoke at each endpoint goes to $4$, and every spent edge between common vertices is selected. The core deficit is zero. The two side extensions now yield a nonpositive total deficit.

In both cases the packing is edge-disjoint. The component contains every link neighbor of each retained vertex, so the cover obligation on marked spokes is complete. Edges between the private sets create no triangle at either endpoint. All spent edges outside the marked spokes have been selected. Removing the marked and selected edges therefore extends a packing and cover of the residual graph with the required budget.

## Exact endpoint check

The checker generates every private graph up to isomorphism among labelled graphs of order zero through six and maximum degree four. For each, it enumerates all four labelled contact sets satisfying the capacities above. It keeps connected endpoint link components. It rejects an observed codegree above four, an endpoint spoke of codegree below two, or a four-vertex common set spanning at least four edges. In the last test the codegree bound guarantees the observed common set is complete. The private graphs have maximum degree four because each private vertex in the link is on an endpoint spoke of codegree at most four.

For each private triangle packing, the [matching-first optimizer](../code/private-matching-cost.hpp) enumerates the private matching and contact matching. Their endpoints are disjoint. Every private endpoint of a residual contact whose common endpoint lies outside $L$ must belong to $Q$. If these compulsory vertices form $R$, a minimum suitable $Q$ has size $n-\alpha(P'[V(P')\setminus R])$, where $P'$ retains private edges outside the packed and matched edges. The maximum independent set is computed by including or excluding a least vertex. The optimizer takes minima over matchings avoiding $B$.

| Endpoint test | Patterns |
|---|---:|
| Admissible contact patterns | 200,088 |
| Singleton alternative succeeds | 194,148 |
| Remaining sides admitting the fixed $4$ alternative | 5,940 |
| Remaining sides with positive cost | 0 |

The worst remaining cost is zero. Since each endpoint independently satisfies the disjunction and uses the same distinguished clique vertex, there is no compatibility assumption about which private extensions the two sides choose.

From the repository root run

```sh
python3 topics/tuza/five-clique/verify.py
```

The [driver](verify.py) checks the two displayed core certificates, enumerates all singleton core matchings and covers, generates every private graph class, builds the [side enumerator](spiked-edge.cpp) and compares the new census with the [recorded result](results.json).

An independent, non-blind agent-assisted review rebuilt the private graph classes and enumerated covers before matchings. It checked a concrete packing and cover for each of the 194,148 singleton cases and a concrete extension withholding the spoke to $4$ for each of the other 5,940. [Independent review and replay](review/README.md)

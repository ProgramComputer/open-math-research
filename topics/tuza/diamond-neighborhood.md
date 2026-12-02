# Reducing an edge whose common neighbors induce a diamond

Suppose every edge of a finite simple graph belongs to at most four triangles. Let $u,v$ be adjacent and let their four common neighbors induce $K_4$ minus an edge. In the link $G[N(u)]$, take the component containing $v$, and at $v$ take the component containing $u$. If each component has at most six vertices outside the common neighbors and the opposite endpoint, then a Puleo edge reduction deletes the spokes into these two components. In particular this applies whenever both endpoints have degree at most eleven. It places no degree bound on vertices elsewhere.

Independent agent-assisted review passed for the stated lemma. **Lean/Rocq coverage is ⬜ None.** [Independent argument, finite checks and limits](review/diamond-independent-review.md)

## The core and the two sides

Write $u=0,v=1$, let $2,3$ be the degree-three vertices of the diamond and $4,5$ its nonadjacent tips. The core is $K_6-45$. At each endpoint the opposite endpoint and $2,3$ already have degree four in its link. Each tip has link degree three in the core. Thus a private vertex can contact only the tips, and each tip has at most one private contact on that side.

Write $P$ for the private vertices in the chosen component of one endpoint's link. Each component of the graph induced on $P$ meets a tip by a contact edge. Form $D$ on $P$ and the two tips, retaining the private edges and contacts. Every private vertex has degree at most four in $D$. The two sides have disjoint private vertex sets, since a vertex on both would be a fifth common neighbor.

## A finite matching lemma with two tips

For a set $T$ of tips, define $d(T)$ as the minimum of $|Q|-|M|$ over private sets $Q\subseteq P$ and matchings $M$ in $D$ avoiding $T$, subject to $E(D-Q)\subseteq M$. A matching adds its triangles at the endpoint to the packing. Adding the link edges $M$ and spokes to $Q$ to the cover increases its size by $|M|+|Q|$, so the net cost after allowing two cover edges per added triangle is $d(T)$. The set $T$ records tip spokes already spent by the core packing.

When $|P|\le6$, the following hold for both tips $a,b$:

$$
\max\{d(\{a\}),d(\{b\})\}\le 1,\qquad
\min\{d(\{a\}),d(\{b\})\}\le0\ \text{ or }\ d(\{a,b\})\le1.
$$

The [finite check](code/diamond_boundary.py) enumerates all labelled private graph masks at orders zero through six, grouping them into orbits under adjacent vertex transpositions. It tries every ordered contact choice on a representative. The admissible counts by order are $1,3,10,34,156,598,2818$. It computes each minimum by enumerating $Q$. All edges left outside $Q$ must be mutually disjoint and avoid $T$. Once forced into $M$, those edges extend by a maximum matching off their endpoints and the forbidden tips. Enumerating the fate of one available vertex computes that matching number exactly. There are 25 distinct triples of minima across the 3,620 patterns. [Counts and core certificates](results/diamond-boundary.json)

## The two core packings

Triples denote triangles and pairs denote edges. Each row covers all core triangles through $0$ or $1$ and includes each spent edge outside these two vertices. The finite check tests these properties directly.

| Core packing | Core cover | Available cover budget | Spent tips at $0,1$ |
|---|---|---:|---|
| $013,025,124$ | $01,03,13,24,25$ | $1$ | $5$ and $4$ |
| $025,034,124,135$ | $01,23,24,25,34,35$ | $2$ | both at each endpoint |

If either side has a single-tip minimum at most zero, relabel the tips or endpoints so that the first packing spends that tip on that side. On the other side the single-tip minimum costs at most one. Otherwise both sides have a two-tip minimum at most one, and the second packing pays both costs.

The side matchings avoid every tip spoke spent by the core. Their new triangles cannot share an edge across the two sides. Each spent edge outside the endpoint stars is in the cover, and every triangle using a retained spoke has its link edge in the core or in one of the two sides, where the construction covers it.

Let $F$ be the union of the spokes into the two chosen link components. It contains $uv$. In $G-(F\cup X)$ all packed edges have been deleted, and $X$ covers every triangle using $F$. A packing and cover from the smaller graph therefore extend to $G$ with increments $|S|$ and at most $|X|\le2|S|$, respectively. Spokes into other link components need not be deleted. Edges between private sets cannot occur in a triangle using a retained spoke.

## Scope and reproduction

No choice rule among maximum-codegree edges was needed. This configuration lies outside Tsujimura's restricted-overlap classes: the six edges among $0,1,2,3$ each have four common neighbors. For comparison, in the case of four common neighbors inducing $K_4$, the resulting $K_6$ has every edge saturated at codegree four. All triangles using its edges are internal. Taking two parts of size three, the six internal edges of the parts form a cover; the four triangles $012,034,135,245$ are edge-disjoint. Thus its whole edge set also reduces. Together these observations remove the five- and six-edge common-neighbor graphs in the stated degree range. [Tsujimura, Theorems 1.1–1.2](https://arxiv.org/html/2611.11128v2#S1)

From the repository root:

```sh
python3 topics/tuza/code/diamond_boundary.py --output topics/tuza/results/diamond-boundary.json
```

The main check uses only the Python standard library. The independent checker allows additional covers through tip spokes and enumerates the whole core. It certifies the same ambient reduction through a separate construction. [Independent checker](review/diamond-independent-check.py) · [Independent certificates](review/diamond-independent-results.json)

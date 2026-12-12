# One triple contact at a five-clique

Let $C$ be a five-clique on vertices $0,1,2,3,4$. Suppose the exterior vertices seeing at least two vertices of $C$ have the following distinct contact sets, with one vertex for each listed set. Vertex 5 sees $0,1,2$. Vertices $6,7,8,9,10,11$ see respectively $03,04,13,14,23,24$. There may also be vertex 12 seeing $34$. All exterior edges are arbitrary. In maximum degree eleven and book number five, both configurations have a Tuza reduction if each edge belongs to at most five four-cliques. The case with vertex 12 also follows without the four-clique bound. Only the degrees of centers 3 and 4 need the bound eleven.

A reduction consists of a nonempty edge-disjoint packing $P$ and a set $X$ of at most $2|P|$ edges hitting each triangle that shares an edge with $P$. Deleting the edges of $P$ and $X$ preserves any packing in the remainder for extension by $P$. Its triangle covers extend by $X$. Thus either configuration is impossible in an edge-minimal counterexample satisfying the hypotheses.

## Core and endpoint neighborhoods

Each JSON entry gives a core packing and purchased edges. The core consists of the ten clique edges and the listed incidence spokes. The checker constructs its triangles, verifies the packed triangles are present and edge-disjoint, and checks that the purchases hit all core triangles. At each of $0,1,2$ buy every occupied exterior spoke still unpaid. These vertices require no further information. After the purchases the three core recipes in the case without vertex 12 have signed costs $-4,-2,-2$, in their file order. In the case with vertex 12 the costs are $-6,-1,-2,-2$.

At center $c$ equal to 3 or 4, the four other clique vertices leave room for at most seven exterior neighbors. The first three exterior positions are the page vertices in order of their other clique endpoint $0,1,2$. The page on $34$, when present, occupies the fourth position. The remaining positions represent vertices with no other clique contact, padded to seven by isolated positions as needed. Let $L$ be the graph of exterior adjacencies on these positions.

By the book bound a page vertex has degree at most four in $L$. Its spoke to $c$ already has the other clique endpoint as a common neighbor. Each other exterior vertex has degree at most five in $L$. In the case without vertex 12, further require that the neighborhood in $L$ of each vertex $v$ induce at most five edges. Each such edge supplies a distinct four-clique on $cv$. No lower bound on these degrees is used.

Let $O$ denote the exterior spokes occupied by the core packing and $F$ those purchased in the core recipe, indexed by exterior endpoints. The package computes the following sufficient local extension cost.

1. Pack an edge-disjoint set $T$ of triangles of $L$ and buy all their edges. Remove their rims from $L$, leaving $J$. Their signed cost is $|T|$.
2. Choose the purchased spokes $B$ with $F\subseteq B$. The additional cost is $|B|-|F|$. Choose a matching in $J$ that avoids the vertices of $O$. For each matched edge buy that rim and pack its triangle with $c$, contributing minus one per match.
3. In the induced graph $J-B$, an occupied core spoke with unpaid endpoint must be isolated. Any matched unpaid endpoint must either be isolated or be matched along its only edge to a vertex whose only edge is also that edge. Otherwise a triangle through its packed spoke is missed. Conversely, these conditions suffice. The maximum allowable matching comprises a maximum matching on the purchased or isolated vertices outside $O$, together with each isolated edge component of $J-B$ disjoint from $O$. The former matching uses edges of $J$. The conditions can be checked independently for every $T,B$.

The three terms give the signed cost in addition to the core charge. A padded position is isolated and is never required by $O$ or $F$. Any redundant purchase there can be omitted.

The two local packings have disjoint rims. Their exterior vertex sets intersect in at most the page on $34$. Purchased rim edges protect their packed outer triangles against every completion. A triangle through an unpaid packed spoke at 3 or 4 either uses another clique vertex and is covered in the core, or comes from an edge of the complete exterior graph $L$ at its center and is covered locally. Every triangle on a packed clique edge occurs in the core. This accounts for arbitrary exterior edges lying outside both neighborhoods.

## Finite replay

The C++ domain checker visits every one of the $2^{21}$ graphs on seven labelled positions, grouping orbits under permutations of the page positions and permutations of the other positions. It restricts only the degrees and the optional four-clique condition given above. The price checker enumerates $T$ and $B$ and computes the matching size on every vertex subset. The Python checker runs through all page-label permutations when comparing a local graph with each literal recipe. For each endpoint role, it retains the componentwise maximal vectors of signed local costs across those recipes. Every pair of allowed endpoint graphs has its costs bounded above by one of the tested pairs of maximal vectors.

| Page on 34 | Admitted labelled links per endpoint | Orbits per endpoint | Maximal ordered pairs | Recipes | Largest minimum signed excess |
| --- | ---: | ---: | ---: | ---: | ---: |
| Absent | 1,385,637 | 13,029 | 9 | 3 | 0 |
| Present | 1,326,851 | 12,636 | 6 | 4 | 0 |

Run with Python 3.10 or later and a C++20 compiler.

```sh
sh run.sh
```

The two product checks and their literal recipes were developed in this investigation. A separate local implementation using matching and vertex-cover prices agreed on all 454,144 entries from the initial, more restricted single-center search. The packaged replay uses the larger domains in the table and the vertex-subset matching implementation. No Lean or Rocq coverage is claimed.

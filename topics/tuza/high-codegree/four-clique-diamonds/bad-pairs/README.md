# Two ordinary Hall failures cannot meet across an edge in five four-cliques

Let $G$ be a finite simple edge-minimal counterexample to Tuza’s triangle packing–covering inequality, with maximum degree at most eleven and at most five triangles through any edge. The link of $x$ is the induced graph $G[N(x)]$. Consider the 84 supplied ordinary Hall-failure links in [the input list](input.jsonl). If $xy$ belongs to exactly five four-cliques, at most one of its two links can belong to this list.

Here “ordinary” means that every vertex of the link belongs to at most five link triangles. A Hall failure means that some set $S$ of vertices, each in five link triangles, meets fewer than $2|S|$ distinct link triangles. For an edge $xy$, the number of four-cliques using it equals the number of edges induced on $N(x)\cap N(y)$, and also equals the number of triangles using $y$ in the link of $x$. This identifies precisely the root roles that must be paired.

## Reduction

Write $U$ for the union of the edges of a nonempty edge-disjoint triangle packing $P$. Suppose $X$ is a set of edges satisfying $|X|\le 2|P|$ and covering every triangle that uses an edge of $U\setminus X$. Delete $U\cup X$. A packing of the remaining graph extends by $P$, and a triangle cover extends by $X$. Since at least one edge was deleted, edge-minimality gives

$$
\tau(G)\le \tau(G-(U\cup X))+|X|
\le 2\nu(G-(U\cup X))+2|P|\le 2\nu(G).
$$

Thirty of the 84 inputs have a single-center reduction, checked directly against their graph6 links. A packed edge left unselected is either a spoke at that center or an edge with five known common neighbors, so all of its triangles are present in the check.

For each of the other 54 links, take every vertex occurring in exactly five link triangles. The 352 choices all have exactly five neighbors in the link. If $x,y$ are the proposed centers, these five vertices are the common set $Q=N(x)\cap N(y)$ and their induced graph has five edges. The remaining neighbors of $x$ and $y$ form two disjoint private sets, each of size at most five. A pair of rooted links determines both closed neighborhoods exactly once the copies of $Q$ have been identified. An edge between opposite private sets and an edge to an outside vertex are unrestricted by this construction except for the ambient hypotheses.

The checker tries all 120 orders of each five-vertex common set and retains those giving its minimum edge mask. It canonicalizes each private set separately, padding it to five slots. The minimum link degree is at least two. Thus every actual private vertex has a link edge to a tip or another private vertex and is distinguished from a vacant slot. For each common graph the checker takes the full Cartesian product of the resulting oriented sites and quotients only by a simultaneous automorphism of $Q$ and exchange of the centers. It compares both closed neighborhoods for every resulting pair directly with a relabeling of their graph6 sources.

| Graph on the five common vertices | Root roles | Pair classes | At least six forced pages | Literal reductions |
| --- | ---: | ---: | ---: | ---: |
| Triangle with leaves at two distinct vertices | 32 | 156 | 0 | 156 |
| Four-cycle with a pendant edge | 258 | 25,283 | 12,403 | 12,880 |
| Triangle with a pendant two-edge path | 48 | 276 | 72 | 204 |
| Five-cycle | 14 | 45 | 18 | 27 |
| **Total** | **352** | **25,760** | **12,493** | **13,267** |

The book contradictions count only triangles in the union of the two specified closed neighborhoods. In all other pairs the supplied literal $P,X$ satisfy $|X|=2|P|$. Every edge of $U\setminus X$ is a spoke of at least one center. Its triangles are exactly the ones in that center’s specified closed neighborhood. For example, an added edge between opposite private vertices cannot enter such a triangle, since no center is adjacent to both endpoints. Thus each passing certificate applies to every ambient completion of those two links.

## Reproduction and scope

Run this command from this directory with Python 3.10 or later.

```sh
python3 -B verify.py
```

The [checker](verify.py) reads the [literal packings and covers](literals.jsonl.gz) and the [supplied graph6 list](input.jsonl). It regenerates the pair domain from those 84 rows, tests the Hall failure of each row over all subsets, checks both induced closed neighborhoods per pair, and validates all book contradictions and literal reductions. Search binaries and core-template traces are unnecessary for the replay. The sizes $|P|$ from seven through thirteen occur respectively 17, 667, 6,650, 4,744, 1,052, 129 and 8 times.

This was an agent-assisted finite check. The graph6 list is an input from the separate ordinary-link census. Completeness of that upstream census requires its own enumeration record. For the application to disconnected links, components can be tested separately. A failing component has order at least nine according to the census. If each link vertex has degree at least two, another component would need at least three further vertices, exceeding eleven. Links containing a vertex in six link triangles require a separate analysis. The [weighted proof](../proof.md) treats the other links and uses this two-center check as one of its inputs. Lean or Rocq coverage is absent.

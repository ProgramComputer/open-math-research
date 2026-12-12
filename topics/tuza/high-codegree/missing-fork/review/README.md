# Independent review of the missing-fork exclusion

This agent-assisted, non-blind review concerns an edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and book number at most five. The proposed theorem excludes the induced seven-vertex graph whose missing edges are $23,24,25,56$. The two vertices $0,1$ are universal in this block. [Tuza’s original problem](https://doi.org/10.1007/BF01787705)

**Verdict.** The missing-fork exclusion passes this review. Every retained pair in the final stage received full coverage of its admissible pivot links. The six-edge corollary also follows. The complement of a six-edge common graph has four edges on five vertices. Its connected possibilities are the path, the star and the fork. Its disconnected possibilities are the four-cycle with an isolate, the paw with an isolate, and the triangle with a disjoint edge. The six-clique, four-cycle, paw and missing-fork exclusions leave the house and $K_{2,3}$. The general book-five case remains open.

## From local certificates to a reduction

Let $S$ be a set of edge-disjoint triangles and $X$ a set of edges. For a nonempty set of marked edges $M$, require that every packed edge belongs to $M\cup X$, that every triangle meeting $M$ meets $X$, and that $|X|\leq 2|S|$. Removing $M\cup X$ strictly reduces the graph. If Tuza’s inequality holds in what remains, a packing extends by $S$ and a cover extends by $X$, proving the inequality in the original graph. Deleting edges preserves both the ambient degree and book bounds. A spoke with no triangle gives a reduction by marking it alone. A spoke in one triangle gives a reduction by packing the triangle, marking the spoke, and selecting its other two edges.

Write $W_i$ for the neighbors of center $i$ outside the seven-vertex block. The centers already have five common neighbors. An intersection $W_0\cap W_1$ would give a sixth, so the two private sets are disjoint. Each has at most five vertices. A tip $b$ incident with $d_b$ missing edges has $5-d_b$ common neighbors with $i$ inside the block and thus at most $d_b$ private neighbors in $W_i$. The tip capacities in order $2,3,4,5,6$ are $(3,1,1,2,1)$. If $p\in W_i$, every triangle on $ip$ consists of a tip adjacent to $p$ or a private neighbor of $p$. This proves the exact site degree test. Padding an unused private slot with an isolated label gives degree zero. Every actual private spoke may be assumed to lie in two through five triangles after the immediate reductions.

An omitted site has a certificate consisting of a packing of triangles in the link of its center, a matching using residual link edges, and a set of selected spokes. Cone the matching to the center. Mark the full center star and select the used link edges as well as the specified spokes. The review program expands the packing, verifies edge disjointness, checks every triangle through the center and counts the selection. Every discarded site passed. [Single-center certificate construction](singletons.cpp) · [Direct witness expansion](singleton_review.py)

For a pair of retained sites, packings from the two sides may share a tip but cannot share a tip–parent or private edge. Contacts spend a core spoke only when it is free in the core packing. Every spent tip–tip edge of the core is selected. Each local recipe covers every exterior triangle through one of that center’s marked spokes. A triangle through the center-pair edge lies in the block. No triangle at a marked center edge can use an edge joining $W_0$ and $W_1$. These facts justify adding the two local deficits to the core deficit. The five-tip local oracle expands literal recipes and checks their costs, spent edges, marked triangles and free-spoke use. I inspected its specialization of the earlier paw argument and its handling of a third parent after the other two are packed. I checked every stored core template against the block, including both boundary masks and the interior packing and cover. [Ambient transfer for the paw](../../adaptive-missing-paw/review/ambient-review.md) · [Core template audit](templates.py)

## Symmetry and previous exclusions

The automorphism group of the missing graph on the five tips consists of the identity and the transposition of $3$ and $4$. A representative chosen independently for each site may apply that transposition to just one site. Relabeling the entire core sets the first site’s tip action to the identity, leaving both possible relative actions on the second site. In addition, the five private labels on each side may be permuted independently and the two centers may be exchanged. The review assigns every private vertex its five incidence flags, then minimizes the ordered flags and the private adjacency list over the private labels. It minimizes the unordered pair under a simultaneous tip transposition. The primary calculation minimizes private adjacency masks first. These two canonical forms give the same 23 surviving pair orbits.

Among the 1,057 ordered exceptions there are 269 orbits. In 178, an edge already has at least six common neighbors in the forced graph. In 47 further orbits an edge has five common neighbors spanning at least seven edges. The global book cap makes this set of five exhaustive in any admissible completion. In 21 further orbits a triangle has four common neighbors with at least two edges between them. The third vertex and those four neighbors saturate the book of each edge of the triangle. Thus the earlier six-edge theorem and the four-common-neighbor corollary apply in the full graph. I checked those prior statements and their applicability, and used their recorded reviews for their finite certificates. [Six-edge theorem](../../three-missing/README.md) · [Triangle corollary](../../adaptive-missing-paw/README.md)

## Exposing the third center

All 23 surviving pairs have eleven neighbors at each original center. Vertex $2$ has nine forced neighbors, including $0,1,6$ and three private neighbors on each side. It can have zero, one, or two additional neighbors. Each additional neighbor is outside both original closed neighborhoods. Consequently the complete link of $2$ can be reconstructed by adding binary choices for the private cross edges within that link, the incident edges of the new vertices to old link vertices other than $0$ and $1$, and the possible edge between the two new vertices. I generated these choices by taking all pairs of pivot neighbors and removing the edges or nonedges decided by either original closed neighborhood. The optional counts are $9,16,24$. The admissible assignments give every pivot spoke degree between two and five in the pivot link. The immediate reductions above handle the smaller degrees. All other ambient edges remain arbitrary.

For each stored packing, the review checks every packed triangle, the disjointness of its edges, and the budget. Every spent unselected edge is a mark. The third vertex of any triangle through a mark in a specified star is in its complete neighborhood. The checker rejects a mark outside the three stars. It checks each mark against every possible third vertex in the maximal recorded graph, even for a mark in five forced triangles. A triangle through a mark that avoids $X$ must disappear under the certificate’s edge-absence requirements. Checking this separately for each mark gives a Boolean condition on the optional edges, while the packing and selection give its edge-presence requirements. A structural exclusion gives the analogous presence condition by checking its listed subgraph directly. The two earlier common-neighbor exclusions are monotone under taking admissible supergraphs by the book bound. Finally, the review builds the allowed Boolean assignments directly from the pivot link degrees and subtracts the union of the certified conditions using exact integer bit sets. [Independent pivot and symmetry checks](third_star.py)

## Verified counts

All 69 pair-and-pivot groups have empty uncovered sets. Every one of the 69,714 packing witnesses uses marks only on the stars of $0,1,2$. A second replay removed every shortcut for a saturated edge. All 1,074 occurrences of star edges in five forced triangles already have the same common-neighbor set in the forced and maximal recorded graphs. The complete upper-link check passes for every packing. The 254 remaining witnesses give prior structural exclusions. A condition is counted in the group where it is used. [Machine-readable per-group results](recorded-run.json)

| Additional pivot neighbors | Labelled assignments | Packing witnesses | Structural witnesses | Distinct conditions |
|---:|---:|---:|---:|---:|
| 0 | 9,028 | 798 | 27 | 825 |
| 1 | 526,899 | 5,477 | 69 | 5,546 |
| 2 | 41,989,153 | 63,439 | 158 | 63,597 |
| Total | 42,525,080 | 69,714 | 254 | 69,968 |

The full one-center domain contained 231,601 orbits and 44,487,959 labelled sites. Of 149,359 independently reconstructed single-center witnesses, 116,090 used no interior link triangle, 26,377 used one, 6,066 used two, 818 used three, and eight used four. Separately, the narrow original obstruction reconstructed exactly the 56 forced edges of the two prescribed neighborhoods. Its three counts were 400, 23,792 and 1,922,465, all covered by packing witnesses. [Narrow local theorem](../../changing-centers/README.md)

## Reproduction

Python 3.10 or newer checks the packaged core templates and all compressed pivot witnesses with the following command from the `missing-fork` folder.

```sh
python3 -B review/audit.py
```

The full review command also runs the package replay, reads its generated site keys and ordered pair exceptions, verifies all orbit classes, and independently constructs and expands a singleton witness for every discarded site. It uses a C++20 compiler and the build tools required by the [package replay](../replay.py).

```sh
python3 -B review/audit.py --rebuild
```

For a retained working directory from `replay.check`, `--replay-work DIR` takes `sites.txt` and `exceptions.txt` as inputs. `--record FILE` writes the detailed counts as JSON. I ran the compressed-witness review and the intermediate-output review with Python 3.13.5 and Apple Clang 21.0.0. I used the contact-first domain code from the previously reviewed paw package, the regenerated site keys and the exact list of exceptions from the fixed-star pair scan. I checked those keys against the binary pricing table and matched both pair scans’ exception lists as sets of triples. The numerical results for all 13,527,493,128 ordered, oriented configurations and all 84,215,808 local prices rely on the package implementations. I reviewed the scan’s boundary relabeling, threshold criterion and bitset complement, and the local oracle’s expansion of each recipe. The [package replay](../replay.py) runs those stages. No Lean or Rocq proof is claimed.

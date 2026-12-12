# Independent audit of the four-clique diamond selection

In a finite simple edge-minimal counterexample to Tuza’s inequality with maximum degree at most eleven and book number at most five, one can omit an edge of each four-clique so that every edge in five four-cliques is omitted at least once and every edge in six is omitted at least three times. The five retained edges in each four-clique form a diamond. This non-blind agent-assisted review checked the local-to-global argument and the finite inputs below. It gives a structural consequence about a hypothetical counterexample. Tuza’s inequality for all graphs under these bounds remains open. There is no Lean or Rocq verification.

## Link domain

Every edge is in at least two triangles. An edge in no triangle can be deleted. On an edge in exactly one triangle, pack that triangle, mark the edge, and select the other two edges. In either case edge-minimality gives a contradiction. Therefore a nonempty ambient link has order at most eleven and all degrees are from two to five. Link degree counts triangle pages on a spoke, and the number of link triangles at a vertex counts four-cliques on the same spoke. The predecessor matching and endpoint theorems imply that an edge occurs in at most six four-cliques, the edges attaining six form a matching, and their ends both have degree eleven. An ordinary center has no such spoke. At a tight center there is exactly one.

Triangles and requesting vertices of a link partition among its connected components. Thus all weighted Hall inequalities hold in the link if they hold in each component. A component of order at least nine must occupy the whole link because another component needs three vertices. The three potentially vulnerable components of order eight all have single-center reductions. These also work with an extra component. For a marked spoke to a vertex of the inspected component, each triangle on that spoke stays in that component together with the center. For a marked edge off the center the single-center checker requires five distinct known pages, exhausting the ambient book bound. A selected edge automatically covers all triangles on it. These arguments allow arbitrary further ambient edges.

## Ordinary and tight census

Nauty geng enumerates connected simple graphs up to isomorphism. For every order from three through eleven, the [census driver](census.py) uses `-c -d2 -D5` and the [independent C++ checker](census.cpp) enumerates triangles and rejects vertices in six or more. It determines whether each requesting vertex can take two distinct incident triangles by maximum bipartite matching, using two copies of each requesting vertex. Its full set of failures agrees with the 84 input graph6 strings. Thirty admit a checked single-center reduction.

| Order | Connected graphs | Ordinary admissible graphs | Baseline Hall failures |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 1 | 0 |
| 4 | 3 | 3 | 0 |
| 5 | 11 | 10 | 0 |
| 6 | 61 | 48 | 0 |
| 7 | 385 | 313 | 0 |
| 8 | 3,718 | 3,120 | 0 |
| 9 | 46,711 | 41,516 | 6 |
| 10 | 753,827 | 700,584 | 15 |
| 11 | 14,661,872 | 14,019,422 | 63 |

The remaining 54 links are called exceptional. Checking all 6,410 nonempty subsets of their requesting vertices gives minimum triangle-supply-to-subset-size ratios of $7/4$ in seven links, $11/6$ in 41, $15/8$ in four, and $17/9$ in two. The [separate two-exceptional-center replay](../bad-pairs/README.md) accounts for all 25,760 pair classes across edges in five four-cliques. There are 12,493 book contradictions and 13,267 literal reductions.

The [tight-site audit](tight.py) starts from the earlier matching catalogue. It reconstructs full links, finds additional tight spokes from triangle counts and selects degree-eleven pairs with no further tight spoke. Of 100,119 catalogue rows, 98,321 lie in this domain and contain 10,482 distinct encoded endpoint sites. Give six copies to the tight spoke and two to each spoke in five four-cliques. Maximum matching finds three exceptional sites of deficit three. They occur in four rows. The four [literal certificates](../certificates/tight-exclusions.json) pack 12, 12, 11 and 11 triangles for IDs 3798, 13375, 17522 and 17673. The costs are respectively 24, 24, 22 and 22, and all marks meet a complete center. The weighted checker also compares the entire public tight-site table with the reconstructed set and validates the public four literals.

## Weighted roles and two-center reductions

At a baseline-good center, a requesting spoke may need an increase of $1/4$ when the other endpoint is exceptional. Each such endpoint would give the shared five pages one of four rim graphs. To detect them independently of the producer’s bit-mask table, observe that a five-vertex five-edge graph belongs to the list precisely when every degree is between one and three. A disconnected graph without isolated vertices has a $2+3$ partition and at most four edges. The connected graph is unicyclic. A cycle of length five or four gives the five-cycle or four-cycle with a leaf. A triangle gives a pendant two-edge path, two leaves at distinct vertices, or two leaves at the same vertex. The last shape has degree four.

For every nonempty subset $S$ of requesting spokes, the checker uses baseline demand two per ordinary spoke and six for a tight spoke. It provisionally adds $1/4$ per compatible ordinary spoke in $S$. If this demands more than the number of link triangles meeting $S$, it flags every compatible ordinary spoke in $S$. The geng rerun reproduced exactly the 2,317 graph6 codes and every flagged role bit in the vulnerable ordinary-link table. Of these, 1,527 admit single-center reductions verified from their literal data. The remaining 790 contain 10, 21 and 759 links at orders nine, ten and eleven. Independent subset testing flagged roles in 1,391 baseline-good tight sites.

The [weighted checker](weighted.py) starts from the original graph6 links and the reconstructed tight sites. For every exceptional role it takes one canonical root orientation. On the opposite side it keeps every relative orientation. It allows all permutations of the five common vertices and independent permutations of both private sets. For each oriented row it compares the reconstructed closed star with a relabeling of the actual source link. The axes of the Cartesian products are sorted by the resulting site encodings, giving the literal-file indices. The three role sets contain respectively 195, 2,426 and 477 canonical rooted types before the opposite-side orientations are expanded.

| Five-vertex rim | Opposite center | Left axis | Right oriented axis | Six-page exclusions | Valid literals |
| --- | --- | ---: | ---: | ---: | ---: |
| Triangle with leaves at distinct vertices | Ordinary | 12 | 3,944 | 0 | 47,328 |
| Triangle with leaves at distinct vertices | Tight | 12 | 8 | 0 | 96 |
| Four-cycle with a leaf | Ordinary | 160 | 107 | 471 | 16,649 |
| Four-cycle with a leaf | Tight | 160 | 830 | 0 | 132,800 |
| Triangle with pendant two-edge path | Ordinary | 18 | 487 | 2,104 | 6,662 |
| Triangle with pendant two-edge path | Tight | 18 | 5 | 0 | 90 |
| Five-cycle | Ordinary | 5 | 460 | 637 | 1,663 |
| Five-cycle | Tight | 5 | 10 | 24 | 26 |
| **Total** | | | | **3,236** | **205,314** |

For each excluded pair the union of the two closed stars shows at least six distinct pages through one rim edge. For every other pair the checker verifies an actual nonempty edge-disjoint triangle packing $P$ and selected edges $X$ in that union. All satisfy $|X|=2|P|$. Each spent but unselected edge meets a specified center, and $X$ hits every triangle using it. No information about edges between opposite private sets or outside the two links is used. Deleting the packing edges together with $X$ permits adding $P$ to a packing of the smaller graph and $X$ to its cover, contradicting edge-minimality.

## Global selection

Use local demand $7/4$ at an exceptional end of a five-four-clique edge and $9/4$ at the opposite end. The two-exceptional-center exclusion makes those cases disjoint. Give the other five-four-clique edges demand two at each end, and give a six-four-clique edge demand six at each end.

At an exceptional center the enumerated ratio proves every actual local inequality. At a remaining center suppose some subset fails for its actual demand. Its baseline inequality passed. It must therefore contain at least one spoke to an exceptional vertex. The provisionally augmented inequality for the same subset also fails because it includes every such increase. The selection of *all* compatible spokes in each provisionally failing subset flags this actual exceptional-neighbor spoke. Its geometric exclusion in the table contradicts the assumed adjacency. The actual local inequalities hold at every center.

For any set $A$ of requesting edges take the local subset $A\cap\delta(v)$ at each vertex $v$ and sum. Let $A_5$ and $A_6$ be its edges in five and six four-cliques respectively. Each touched four-clique can contribute at most once at each of its four vertices. Writing $N(A)$ for the four-cliques containing some edge of $A$ gives

$$
4|N(A)|\ge 4|A_5|+12|A_6|.
$$

Apply bipartite Hall to one copy of every five-four-clique edge and three copies of every six-four-clique edge, with neighboring four-cliques as resources. For any subset of copies, taking all copies on the same support gives the strongest inequality because the neighborhood stays fixed. Each copy can therefore choose a distinct four-clique to omit its edge. Choose an arbitrary omission in the remaining cliques. This proves the stated selection.

## Replay

Use Python 3.10 or later, a C++20 compiler, nauty geng and the repository’s predecessor code. In the commands below `diamonds` is the full path to the four-clique-diamonds package and `geng` is the executable. The test used nauty’s 2.6 source with `NAUTYVERSIONID` base 26040. The SHA-256 of `geng.c` was `0713ad87d9088681d27b76cd2aa09ba5ffd341c7efe3cba106db1b06371db92e`. Exact graph6 comparisons use the generator’s chosen labels.

```sh
python3 -B census.py "$geng" --quarter "$diamonds/certificates/vulnerable.jsonl.gz"
python3 -B quarter-audit.py ../bad-pairs/input.jsonl
python3 -B ../bad-pairs/verify.py
python3 -B weighted.py "$diamonds/certificates" --tight-root "$diamonds/../tight-edge-matching"
```

The last command rebuilds the tight-edge predecessor catalogue from its repository templates. Passing `--survivors path/to/survivors.json` in place of `--tight-root` uses the saved sorted 100,119-row output for a shorter replay. The weighted checker reads the published literal records directly. It shares the earlier pair checker’s private-slot canonicalization, source decoder and single-center literal verifier. The weighted census, whole-product construction and two-center arithmetic are independent of the producer’s weighted implementation.

# Independent review of the four-owner theorem

24 December 2026. Agent-assisted mathematical and computational review. I received the proposed argument and the expected structure of the last two cases. I wrote the independent enumeration before inspecting the C++ implementation and supplied a second argument for those two cases. This was an open review. I make no priority claim. There is no Lean or Rocq verification.

**Verdict.** The [four-owner proof](../four/four.md) passes. Suppose a finite simple graph has **one maximum packing** of edge-disjoint triangles with at most four exceptional owners. The number of ordinary owners is unrestricted. Then at most twice the packing size in edges suffices to meet every triangle. This proves a restricted case of [Zsolt Tuza's conjecture, 1990, Graphs and Combinatorics 6, 373–380](https://doi.org/10.1007/BF01787705). I checked the [reproduced abstract](https://www.researchgate.net/publication/226919344_A_conjecture_on_triangles_of_graphs). The publisher's full text was unavailable to me. Choosing the maximum packing size as the upper bound in Tuza's formulation gives the strongest instance. The proof leaves the general conjecture and classification at equality open.

## Reduction to the finite problem

I checked the definitions and the needed arguments in the unit and tip lemmas, the forest proof, the marked-pair lemma, the demand test and the fan proof.

* A four-clique unit has one packed face and three unused edges. A five-clique unit has two packed faces and four unused edges. The requirement that every other edge be unused ensures that a repacked unit cannot conflict with an unchanged owner. The unit lemma gives a partition of the ordinary owners and puts every triangle in the residual graph $R$ inside a unit. Each unit admits a minimum cover containing any one of its edges. A matching of opposite edges works on four vertices. On five, put the designated endpoints together in a partition into a triple and a pair, and take all edges within the parts.
* If two units share an edge, the duplicated cover payment saves one. Delete the three edges of one exceptional owner. The surviving packing is maximum because any larger packing could be extended by that owner. Every surviving edge retains its packed or unused status. Hence no new unit arises and no old unit disappears. The same $R$ and the prescribed unit covers remain valid. Three deleted edges, at most six additional payments from the demand test and one saving give the required net eight.
* The demand test works for arbitrary initial minimum unit covers. Its graph is a subgraph of the owners' vertex-intersection graph. In the marked-pair proof only the part of the outside-tip lemma through the existence of the two four-cliques is needed. The subsequent exclusions of further cross edges are made in $R$. Thus the use of that lemma does not require a forest. In the demand test a matched head pays all its own edges and settles its outgoing obligation. A demand on three owners forces the unique cycle, so the orientation choices for different such demands cannot conflict. In particular any graph on at most three owners passes this test.
* For the common-vertex case, edge-disjoint units satisfy the fan theorem's overlap hypothesis. They also give the stronger input that the residual triangle components are cliques of order four or five. There is no need to delete other edges at the common vertex.
* Outside these cases the four-vertex intersection graph must have at least five edges. Two owners cannot share two vertices. Either all intersections occur at separate points or exactly three owners have one common point and the last owner meets two or three of them elsewhere. The independent checker generates the vertex incidences from subsets of the owner indices, discards repeated intersections, allows at most three vertices per owner, then compares under all 24 owner permutations. Private vertices fill the remaining places uniquely. This recovers precisely the four templates.

## Pages and payments

The residual graph on the union $S$ of the four vertex sets is taken before any cover is bought. No triangle-free assumption is appropriate. A triangle with one exceptional edge is a page. With at least two exceptional edges, all three vertices are in $S$. The latter class includes each owner itself.

The tip lemma allows pages on one base or all three bases at one tip. With no internal pages the tip could be external. With an internal tip adjacent in $R$ to exactly two owner vertices, only their base is possible. The type 3 cross-edge restriction is local. Two distinct endpoints on that side would either give a second tip or supply a matching of two cross edges. In the latter case the forest proof's exchange uses two exceptional owners and repacks units to avoid two pairs of incident edges. Units through opposite ends of the page base cannot share an edge, since both of its endpoints would be tips. This argument needs no condition on the other owners' intersections.

I used a different cover search from the C++ recursion. The [Python checker](check.py) stores all 4,096 subsets of the twelve owner edges as positions in a bit set. It requires each candidate subset $F$ to hit every triangle with at least two owner edges and to contain all type 2 bases. For each type 3 owner at least one owner edge is in $F$ because the owner is a triangle. Paying its opposite spoke covers the other two pages. If a unit supplies the spoke instead, require the corresponding owner edge in $F$. With $m$ type 3 owners and $p$ such prescriptions the exact test for this payment scheme is

$$
|F|+m-p\le 8.
$$

The test deliberately counts all separately purchased spokes, even if some coincide. No benefit from a spoke is needed in the test of triangles on $S$. Each type 3 owner has a packed spoke since otherwise its four-clique would make it ordinary. The one-request test fixes the owner first and checks all three possible opposite edges, allowing different completions. A single favorable choice would be insufficient.

## Replication and last two cases

| Owners | Residual graphs | Assignments | Direct | One request | Remaining |
|---|---:|---:|---:|---:|---:|
| 012 034 135 246 | 512 | 37,868 | 37,864 | 4 | 0 |
| 012 034 135 245 | 8 | 3,524 | 3,524 | 0 | 0 |
| 012 034 056 135 | 512 | 59,069 | 58,963 | 104 | 2 |
| 012 034 056 137 | 65,536 | 1,255,662 | 1,255,350 | 312 | 0 |
| **Total** | **66,568** | **1,356,123** | **1,355,701** | **420** | **2** |

The first C++ version allowed type 3 even with an internal tip having exactly two neighbors. This enlarged the search without excluding any real case. I reported the discrepancy. The corrected condition `good && !internal` implements the written rules. I rebuilt the corrected checker with Apple Clang 21.0.0 using C++17, optimization level 3 and assertions. The output matches [its recorded log](../four/verify.log) and the independent counts above.

Both remaining assignments have four type 3 owners. In each case every owner pair has exactly one failing pair of prescribed owner edges among the nine possibilities. At any owner the three failures involve different edges. Thus for any fixed requests the failing pairs form a matching. No clique of the residual matching on $S$ meets every owner, so the requests use at least two units. The smallest nonempty group using the same unit has at most two members. Any one of them has at least two outside partners, at most one of whom is bad.

I also checked all 81 simultaneous choices in each case directly. Some successful pair always has **distinct, nonadjacent** owner endpoints of the requested spokes in the residual graph on $S$. These two spokes necessarily lie in different units.

Independently, neither assignment can occur. The tip $t$ of 012 is outside $S$ because the residual graph there is a matching. Retain 135. For each of the three matching edges take its triangle with 0, and take the page $12t$. These four triangles replace 012, 034 and 056. The checker tests disjointness and all possible intersections of a unit with $S$ and the tip. A unit sees at most one matching edge and at most one of the two spokes to the tip. When both occur they meet, since the unit meets $S$ in at most two vertices. A four-clique can avoid both by taking the face omitting their common vertex. On five vertices label the forbidden edges 01 and 02 and take 034 and 123. The units are edge-disjoint, so the replacements increase the packing size by one.

## Reproduce

Use Python 3.10 or newer with assertions enabled. I used 3.13.5 and only the standard library. From this directory run

```sh
python3 check.py
```

Compare with the [independent output](check.log). The last line should be `PASS`. The failed pairs in the output index the owners from zero in the displayed order and list their prescribed owner edges. The computation verifies a finite relaxation. The arguments above justify its coverage of arbitrary graph orders.

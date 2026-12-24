# Review of the demand graph criterion

24 December 2026. **Independent agent-assisted mathematical review. Pass for the partial theorem.** I checked the [demand argument](cycle.md) in its original form, which added edges between marked neighbors. I found no substantive gap. I subsequently proposed the separate [matching lemma](marks.md), which makes that addition unnecessary. This report is not independent review of my own lemma or of the separation examples below. No Lean or Rocq check or priority assessment is claimed.

## Scope and sources

[Zsolt Tuza, *A conjecture on triangles of graphs* (1990)](https://doi.org/10.1007/BF01787705) asks for a set of at most $2k$ edges meeting all triangles when at most $k$ pairwise edge-disjoint triangles can be packed. I compared the [repository's primary-source record](https://github.com/ProgramComputer/open-math-research/blob/1c3456db79bb7c0cb28be6e7c8f74ed6a59dc53e/topics/tuza/eligibility.md) with the [Open Problem Garden statement](https://openproblemgarden.org/op/triangle_packing_vs_triangle_edge_transversal). In this review Springer returned HTTP 503. The DOI metadata confirmed the author, title and publication details.

Taking $k=\nu(G)$, the proposed proof constructs an integral triangle edge cover of size at most $2k$ in a finite simple graph. It needs one **maximum** packing and one choice of minimum covers for its units that pass the stated test. The argument does not show such a choice exists in all graphs. It proves neither equality classification on these components nor the general conjecture.

## Checks on the argument

1. **Partition of the triangles.** I used the [unit proof](https://github.com/ProgramComputer/open-math-research/blob/1c3456db79bb7c0cb28be6e7c8f74ed6a59dc53e/topics/tuza/connections/packing-units/units.md) only through the partition of the nonexceptional owners and coverage of all triangles of $R$. This part needs neither tightness nor a condition on sealed edges. If there are $r$ exceptional owners, the unit covers cost at most $2(k-r)$. An edge of $R$ can be packed. A triangle distinct from an owner cannot contain two edges of that owner. Consequently the triangles outside $R$ split into exceptional owners, pages, triangles using exactly two exceptional owners and triangles using three. The [tip proof](https://github.com/ProgramComputer/open-math-research/blob/1c3456db79bb7c0cb28be6e7c8f74ed6a59dc53e/topics/tuza/connections/packing-units/path.md) permits precisely the three choices of owner type used here.

2. **Local packing lemma.** I checked the [forest proof](forest/forest.md#the-local-packing-obstruction) for implicit uses of acyclicity. In its notation $t$ cannot equal $d$ or $e$ because $vt$ belongs to $R$. A common neighbor in $R$ of $a,b$ must be $t$. If cross edges in $R$ use both $a$ and $b$, they therefore include disjoint edges $ad,be$ after relabeling. Units through $a$ and through $b$ have at most $t$ in common. On a single side, either one unit contains both prescribed edges, or one uses only the units of packed prescribed edges. In the latter case each chosen unit contains just its own prescription, and the possible common edge touches both prescriptions. One unit can avoid it too. This frees the four required edges for the stated three-for-two exchange. Edges of a third exceptional owner are excluded from this argument by restricting the cross edges to $R$.

3. **Orientation and marks.** Each simple component with at most one cycle admits the stated orientation with at most one outgoing edge per owner. A disjoint pair of surviving cross edges at two type 2 owners requires both bases opposite their intersection. Thus any added edges between marked neighbors stay in the intersection graph. In the original argument two incident marks force the unique cycle on three owners sharing a common vertex. The six other vertices are distinct. Their unpaid cross edges form a triangle-free graph because every triangle of $R$ is already covered. The degree argument gives an independent triple even at maximum degree two, since three nonneighbors cannot be a clique. The complementary three spokes meet every internal demand. Every edge of the auxiliary graph between the group and an outside owner points toward the group. No new mark can touch the group from outside, since the addition rule would create a second cycle. The group has no three-owner demand. Thus the original group rule is sound independently of the new matching lemma.

4. **Two-owner payments.** For an isolated mark directed toward $B$, the two bases and two additional spokes cost four and cover the marked pair and the outgoing job at $B$. The tail has no other outgoing job. A type 1 owner can buy both spokes on its outgoing pair. At any other vertex of that owner at least one incident edge has then been paid. A type 3 owner can prescribe a spoke on its outgoing pair by the local lemma and buy the opposite edge to cover the pages. After these payments, any still unpaid outgoing pair of an unmatched type 2 owner has no disjoint cross edges. A pairwise intersecting family of edges in a bipartite graph has a common endpoint, since an edge avoiding the common endpoint of two intersecting edges would close a triangle. The chosen spoke may lie on the head owner. The tail pays for it without altering the head's plan.

5. **Three-owner payments.** A surviving three-owner triangle forces a cycle with three distinct pairwise intersections. Edge-disjointness gives three further distinct vertices, one private to each of the three owners. The intersections determine the demand uniquely. A type 1 owner always buys its central edge here. Any incident isolated mark fully pays a cycle owner because an attached tree edge points inward. Otherwise a type 2 owner can direct its outgoing edge through the shared endpoint on its paid base. Its central edge is the other spoke there, so buying it settles both jobs. With three type 3 owners the local lemma at both ends permits at most one surviving demand per pair using exactly that pair. If a pair is empty or a side can pay its central edge for that pair, one orientation works. If neither occurs, the three private vertices carry all three unpaid cross edges in $R$, contradicting the unit covers. Each component needs at most one such orientation choice.

6. **Accounting.** The group rule uses three additional payments beyond three bases. Each remaining mark costs four including its bases. Every other exceptional owner costs at most two, with repeated purchases harmless. This proves the bound even with isolated vertices, coincident payments or an empty packing. A simple graph on at most three owners automatically passes.

**Exposition.** The type 3 rule should explicitly require hitting the remaining two-owner demands on its outgoing pair. A cross triangle already met by a unit cover imposes no obligation when choosing a central edge. Choose the cycle orientations and any prescribed special payments before filling in the other purchases. In particular a type 2 central payment replaces its ordinary second payment.

## Separating the hypotheses

The distinction from the intersection graph holds even when one may change the maximum packing. A cone over a path on $2m$ vertices, $m\ge4$, has a unique maximum packing. Every triangle contains the apex and corresponds to a path edge. The unique perfect matching gives the packing. The apex lies in no four-clique. All owners are exceptional, the intersection graph is $K_m$, and the demand graph is the path on $m$ owners.

A seven-vertex example with an actual three-owner demand is the union of the cliques $abcx,abcy,dxz,dxc,dyc$. The first two form a five-clique missing $xy$, which packs at most two triangles. Three edge-disjoint triangles would use all nine edges and give even degree at $x$, which has degree three there. The last three are the only outside triangles and permit two only by choosing $dxz,cdy$. Four are attainable, so both choices are forced. With $cy$ used, the only remaining triangle on $y$ is $aby$, and the four-clique on $a,b,c,x$ can supply only one more triangle. The maximum packings are $aby,bcx,cdy,dxz$ and its image under interchanging $a,b$. In the first packing, only $ac,ax$ are unused. All owners are exceptional. The rule for the page $acx$ selects $cx$, leaving $abc,abx,acy,bcy$ as demands. Thus the intersection graph is $K_4$ minus an edge, whereas $J$ is a triangle and an isolated vertex.

### One triangle component beyond both earlier tests

The following example also excludes the [earlier sufficient condition on a triangle edge cover](https://github.com/ProgramComputer/open-math-research/blob/1c3456db79bb7c0cb28be6e7c8f74ed6a59dc53e/topics/tuza/pseudoforest/README.md).

Start with five copies of $K_5$, indexed by the two rows and three columns of a rectangular array. For every cell identify a vertex of its row clique with a vertex of its column clique. Use a distinct vertex for each cell and no other identifications. The five cliques have $25-6=19$ vertices in total. Their edge sets are disjoint. A triangle edge cover requires at least four edges in each clique, hence at least twenty edges on those nineteen vertices. Every subgraph of a pseudoforest has at most as many edges as vertices. Thus even a larger graph containing these cliques cannot admit a pseudoforest triangle edge cover.

Take a cone with apex $v$ on the path $x_1,\ldots,x_{20}$. For $i=0,\ldots,4$ identify $x_{4i+2}x_{4i+3}$ with an edge between two private vertices of one of the five cliques, using each clique once. These choices exist since each clique has at most three cell vertices. All other cone vertices are new.

Every triangle lies either in the cone or in one clique. In the union of cliques a triangle using several cliques would require three pairwise intersecting cliques, contrary to the bipartite pattern of intersections. The path vertices induce only the path. Each new path edge has at least one fresh endpoint whose only neighbors are its path neighbors and the apex. Therefore each triangle using such an edge contains the apex. The nineteen cone triangles form an edge-sharing chain, and each clique meets that chain in its designated edge. All 69 triangles form one component under edge-sharing.

At most two triangles can be packed per clique and ten in the cone. The path's unique perfect matching uses the odd-indexed path edges, disjoint from the five designated edges. It can therefore be combined with two packed triangles in every clique, giving $\nu=20$. Every maximum packing must attain all six bounds. The ten cone owners are forced by uniqueness of the perfect matching. Each five-clique is a unit. The apex lies in no four-clique, so exactly the ten cone owners are exceptional. Their intersection graph is $K_{10}$, whereas every demand joins consecutive cone owners. The demand graph is a subgraph of a path for **every** choice of the unit covers.

## Reproducible checks

Use Python 3.10 or later with assertions enabled. I used Python 3.13.5. Run from [cycle-audit](cycle-audit/). For the last command, put [graph8.g6](https://users.cecs.anu.edu.au/~bdm/data/graph8.g6) and [graph9.g6](https://users.cecs.anu.edu.au/~bdm/data/graph9.g6) from [Brendan McKay's graph collections](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) in that directory or supply their paths.

```sh
python3 -B local.py
python3 -B separate.py
python3 -B check.py graph8.g6 graph9.g6
```

[The local test](cycle-audit/local.py) checked the seven-vertex example and 4,022 abstract three-owner configurations. It varies the page type at each owner and the surviving two-owner demands on each pair, excluding violations of the type 3 spoke rule and the triple of unpaid private edges. The tested cases include 63 configurations with three type 3 owners. These abstract patterns need not be realizable as maximum packings. [The larger example](cycle-audit/separate.py) checked the 30-vertex graph, its triangle component, the separate packing bounds, the unique cone packing and all 32 payment patterns on the designated edges.

[The graph test](cycle-audit/check.py) checked the exchange in the matching lemma with distinct and coincident tips and three cones. It then read the two graph6 collections. To enumerate maximum packings it chooses an edge of one available triangle. A packing either omits the edge or uses one of the triangles containing it. Recursing on the available triangles and keeping all maximizing branches is exhaustive. It reconstructs units, pages and marks before buying unit covers. It checks that the prepayment marks form a matching and that each outside-tip mark has the stated two overlapping four-clique units. It enumerates all minimum unit covers by subsets. For each passing assignment it constructs one cover and checks every original graph triangle and the cost. The test does not enumerate every valid orientation or payment choice.

| Quantity | 8 vertices | 9 vertices |
|---|---:|---:|
| Graphs in the input | 12,346 | 274,668 |
| Maximum packings | 66,651 | 2,132,038 |
| Marked pairs before unit covers | 9,848 | 251,878 |
| Such pairs with an outside tip | 496 | 6,120 |
| Packing and unit-cover assignments | 104,116 | 2,893,830 |
| Passing assignments | 76,314 | 1,659,011 |
| Passing assignments with a cycle | 14,388 | 460,358 |
| Passing assignments with a three-owner demand | 11,988 | 386,030 |
| Packings with a passing assignment | 43,029 | 1,058,948 |
| Such packings failing the intersection test | 5,682 | 302,971 |
| Graphs passing for some choice but failing the intersection test for every maximum packing | 636 | 38,000 |

No construction failed. The input SHA-256 values in order were `546a249902101c97d3aa590f93e53366854bd0a6f405aa59bdb32d25c57f845a` and `839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123`. These finite checks complement the proof.

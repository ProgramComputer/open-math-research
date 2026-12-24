# Sources, limits and reproducible checks

[Overview](README.md) · 24 December 2026 · Research notes, no priority claim

The [repository source screen](https://github.com/ProgramComputer/open-math-research/blob/07a420e0ff24daa595d212d923ed2fcd33f5d104/topics/tuza/eligibility.md) for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343) records [Zsolt Tuza, *A conjecture on triangles of graphs*, 1990, pp. 373–380](https://doi.org/10.1007/BF01787705) and credits the earlier problem from the Eger meeting. The source screen used the publisher abstract. This round did not retrieve a fresh copy of the earlier problem page or the paywalled article. The exact target is the unrestricted inequality for integral packings and covers on finite simple graphs. No full resolution was found in these bounded searches.

## Prior work and scope

* [Hatami, Lovász and Szegedy, *Limits of local-global convergent graph sequences*, v2, Theorem 10.5 and Corollary 10.6, p. 20](https://arxiv.org/pdf/1205.4356v2#page=20) explain why growing locally convergent hyperfinite bounded-degree sequences also converge in the stronger colored-neighborhood sense. For each fixed cell the strips have bounded degree, are hyperfinite, and their local laws stabilize because an interval of fixed radius eventually sees no wraparound. A global marking can therefore be meaningful in this regime. The [transfer](transfer.md) gives the relevant error directly and requires no general graphing representation theorem. The layered incidence trees in [the local obstruction](local.md) arise from a different regime. Their finite approximants have minimum incidence degree at least three for $d\ge3$ and girth tending to infinity. They are not hyperfinite. To split them into components of uniformly bounded size eventually leaves only forests and costs at least half the number of incidence nodes in removed links.
* [Backhausz, Gerencsér and Harangi, *Entropy inequalities for factors of IID*, v2, Theorem 1, p. 3](https://arxiv.org/pdf/1706.04937v2#page=3) give the edge–vertex entropy comparison for factors on a universal tree cover of a finite connected simple graph. The [second calculation](local.md#a-second-check-and-a-smaller-obstruction-for-cut-laws) spells out the projection, alphabet and entropy terms for $K_{3,d}$. The main lower bound is also proved by an elementary counting argument. See [Gamarnik and Sudan, v1](https://arxiv.org/abs/1304.1831v1) and [Rahman and Virág, v2](https://arxiv.org/abs/1402.0485v2) for limitations of local independent-set algorithms on ordinary sparse random graphs. Their results do not by themselves treat these layered triple constraints.
* [Nie and Verstraëte, v2](https://arxiv.org/abs/2005.00064v2) analyze a random greedy independent-set algorithm on regular uniform hypergraphs of large girth. That supplies a lower bound on independent sets. Here an upper bound is needed for *every* local rule on the incidence tree, and the finite examples must arise from all triangles of genuine graphs. The [existing matching paper in this repository](https://github.com/ProgramComputer/open-math-research/blob/07a420e0ff24daa595d212d923ed2fcd33f5d104/topics/tuza/connections/probability/README.md) uses local clocks for the **packing** and an actual graph cut in a sufficient cover regime. The local obstruction does not invalidate those steps.
* [Vontobel, *Counting in Graph Covers*, Theorem 25, v2, p. 13](https://arxiv.org/pdf/1012.0065v2#page=13), [journal DOI](https://doi.org/10.1109/TIT.2013.2264715), identifies rational local pseudomarginals on a normal factor graph with finite-lift realizability. In our packing problem the indicator of a triangle is copied to each incident edge constraint. At each such constraint the law selects at most one incident triangle, with the prescribed feasible probabilities. For the cover use copies of the edge indicator and a local law that selects at least one edge at each triangle. The explicit cyclic allocation in [the lift argument](lifts.md) constructs this latter law. See also [Ruozzi, AISTATS 2017, `2.2, p. 1050](https://proceedings.mlr.press/v54/ruozzi17a/ruozzi17a.pdf#page=3). These antecedents explain the abstract lift step. They do not identify all triangles in a realizing simple graph.
* Finite structures with prescribed overlaps are studied in [Otto, *Acyclicity in finite groups and groupoids*, v6](https://arxiv.org/abs/1806.08664v6) and [*Amalgamation and Symmetry*, v3](https://arxiv.org/abs/1709.00031v3). The older [*On Groupoids and Hypergraphs*](https://arxiv.org/abs/1211.5656) was withdrawn and is not relied on. Our use of an ordinary mod-two lift depends on the special intersections of the edges of a graph triangle. The separate coset argument uses only the stated retractions and ordinary reduced-word length. No general groupoid acyclicity claim is used. The precise prior scope of prescribed-overlap constructions needs further comparison before any novelty assertion.
* The [partial exchange note in the indexed GitHub results](https://gist.github.com/Magicalliuning/3a38273c2bfae8c5ea9998a1a2f754f4/d426a623b4ff5f375d3ac9175e597a5f8f97fb21) concerns changing packed triangles, not the incidence-lift realization or a full resolution. Searches of indexed X pages gave no matching result. Search coverage, particularly for posts and repositories, is incomplete.

## Search trail

Representative web-index searches on 24 December 2026 included the following strings.

```text
Tuza conjecture Berge girth high girth triangle hypergraph hyperfinite graphing local convergence matchings
Factor IID linear hypergraphs matching transversal stable local high girth approximation recent upper bounds triangle
"hyperfinite" "matching" graphings local global convergence Benjamini Schramm graphlets fractional hyperfiniteness matching
"Tuza" "factor of iid" triangle packing high girth local algorithms "cover"
"Tuza" triangle "covering graphs" graph homology lifts incidence triangle hypergraph girth
"triangle" "girth" graph incidence cover edge triangle high girth realizability 3-uniform hypergraph lift packing Hasse
"high girth" "links" simplicial complexes arbitrarily large high-dimensional expanders coset complex every edge triangles
"coset complexes" "retractions" coset acyclicity generator subsets Otto cover hypergraph groupoid
"entropy inequalities" factor iid hypergraphs tree bipartite Backhausz Gerencser Harangi number of independent sets hypergraphs
"factor graph" graph covers linear programming Vontobel rational local marginal polytope pseudomarginals realizable graph covers theorem
"Z_2-homology" girth double graph homology cover graph theorem
site:github.com "Tuza" "incidence" triangles packing conjecture factor iid lift hyperfinite graphings
site:github.com "Zsolt Tuza" packing triangle "local" lifts girth conjecture
site:x.com "Tuza" packing triangles "girth" OR "graphing" OR "conjecture" triangle covers proof
site:x.com "triangle packing" "covering" "graphings" lifts girth
```

## Reproduction

Use Python 3.10 or later, standard library only, with assertions enabled. From this folder run

```sh
python3 check.py
```

Expected final line is `PASS`. The development check succeeded on 24 December 2026.

* The entropy comparison uses exact integer powers of rational numbers. For $q=83/250,t=4/7$, the tested exponent is $750[dB(q,t)-(d-1)H(q)]$. The comparison is negative for $d=45$ and positive for $d=44$ at these parameters. This does not optimize the threshold. The script also checks a field, root of unity and coefficient directions at $d=45$.
* For small coset tests we use an alternative group of order $d^6$. Write elements as pairs $(x,c)$ of triples modulo $d$. Add the two $x$ vectors, and add the two $c$ vectors with the extra term $(x_i y_j)_{i<j}$ for multiplicands with first coordinates $x,y$. Bilinearity gives associativity and inverses exist by solving for the two coordinates in turn. Three unit generators give the first coordinates and commutators supply the central ones. Omitting a generator removes its coordinate and the two central coordinates involving it. The sum of the first three coordinates gives the layer. At $d=2,3,5$ the code enumerates every triangle of the resulting graph, checks it against the coset list and verifies one incidence per edge per layer. This tests the representation, not the logarithmic girth bound.
* For $K_4$ the code enumerates every two- and three-sheet incidence lift after taking the incidence permutations on a fixed spanning tree to be identities. This normalization is available by relabeling fibers starting at the root and working down the tree. There are three remaining incidences, hence $2^3=8$ and $6^3=216$ assignments. For each, it takes the parity-lift component of one specified starting node, identifies endpoint components, checks edge uniqueness and compares all listed blocks with all triangles computed directly. It need not inspect other components to test that sample.
* For strips using $K_4$ and $n=7,8,9,16$, the code computes the graph triangles directly, checks book sizes, and verifies explicit covers of size $12n+\lceil n/2\rceil$ and packings of size $8n$. These counts are optimal in those tests. Each of the $6n$ copies costs at least two internal edges, and each base edge meets at most two of the $n$ base triangles. The [strip bound](transfer.md) gives the reverse packing estimate. No finite computation establishes the universal claims.
* The cone comparison uses the Petersen graph as a small base. One lift switches sheets on one selected nonmatching edge. The other switches on every edge. The code enumerates all cone triangles, checks identical projected incidence balls of radius four, checks a matching covering every base vertex and computes both cover optima by exact branching on independent sets. The common packing size is ten and the cover sizes are twelve and ten.

# Tuza triangle packing–covering conjecture

**Status.** The general triangle packing–covering conjecture remains open in the sources searched. Independent agent-assisted reviews cover the reductions below. The scope of each formal check is specified below.

The [matching transfer results](one-vertex/transfer/README.md) give sufficient conditions for a factor-two cover after adding a vertex and restoring a matching. The [two-matching theorem](one-vertex/transfer/cut/README.md) allows all cycles and head triangles compatible with independent active heads under its packing and rank hypotheses. An odd-cycle construction rules out the earlier acyclicity test in general. These are reviewed partial results without formal verification.

The [common head set theorem](one-vertex/apex/README.md) proves $\tau(G)\le2\nu(G)$ when every member of a maximum packing either lies in a set $U$ with pages on all three edges, or meets $U$ in a single edge with pages only on that edge and at least one such page. It allows unrelated page tips.

The [unused-vertex theorem](one-vertex/apex/README.md) proves the factor two bound whenever one vertex lies outside a maximum packing and sees at least two vertices of each packed triangle. This permits triangles wholly inside its neighborhood.

The [finite Ramsey bound](ramsey-cover/README.md) extracts a triangle-free graph from any rational fractional triangle cover. Lean checks this finite witness. On paper it gives a saving of optimal order $\sqrt{x\log x}$ relative to twice the fractional packing number $x$. Controlling the loss to integral packing remains open.

The [supported marking theorem](supported-marking/README.md) constructs a cover inside any maximum packing of a four-clique-free graph. Its size is at most $3k-a-r$, where $k$ is the packing size and $a,r$ count members with at least one and at least two pages, respectively. Lean verifies the estimate and the factor-two consequence when $a+r\ge k$.

In a [smallest exceptional graph](one-vertex/exposure.md) under the hereditary joint assertion, deleting any nonempty matching from a link leaves [more than the matching size in vertex cover cost](one-vertex/strict-endpoint.md), even after discarding all edges disjoint from its endpoints. The [proof and checks](one-vertex/README.md#a-test-on-arbitrary-matchings-in-a-link) include a comparison with the earlier restrictions of AI Math Experiments. Deleting [any nonempty part of a star](one-vertex/README.md#deleting-any-part-of-a-star) from this graph leaves $2\nu-\tau\ge2$. Existence of such a graph remains open.

The [one-edge criterion](one-vertex/README.md#deleting-one-edge-before-a-vertex-order) gives the inequality and classifies equality if an initial edge deletion followed by bipartite-link vertex deletions leaves packing number at most two in each triangle component.

The [initial pair theorem](one-vertex/README.md#one-initial-pair-and-successive-bipartite-links) permits two vertices whose links become bipartite after deleting each other, followed by successive single vertices with bipartite links. The first two bipartitions may disagree. A classification of graphs one below equality under the single-vertex rule supplies the extra step.

The [two-link deletion rule](one-vertex/README.md#deleting-an-edge-by-inspecting-two-links) tests the union of the links at the endpoints of an edge after each omits the other. If deleting edges with bipartite union removes all triangles, every subgraph satisfies the inequality and its equality cases are classified. An infinite family separates this rule from one-center tests. Another family shows why restricting the packing to these two centers can cost one cover edge too many.

The [distinguished triangle reduction](one-vertex/README.md#a-triangle-that-all-maximum-packings-must-use-edge-by-edge) uses a bipartite link and a matching edge seen by the exceptional vertex. In a first failure of the joint assertion, it forces three related graphs one below equality. Each has no single edge used by every maximum packing. The obstruction by pairs remains open.

The [equality classification](one-vertex/README.md#equality-for-successive-groups) applies when successive deletions of unmarked groups exhaust the graph. This includes the [earlier case](one-vertex/equality.md) when some vertex meets every odd wheel. Equality holds exactly for four-clique triangle components. The inequality still holds if removing one additional edge or the edges of one additional triangle is necessary.

The [odd-wheel marking theorem](one-vertex/README.md) constrains every minimal counterexample after deletion of any one vertex. It gives a sufficient test by successive vertex groups with changing exceptions. The [further restrictions](one-vertex/README.md#further-restrictions-on-a-first-failure) compare links after deleting a second vertex or a common neighbor. They include a test in which the usable endpoint can change with the neighbor.

The [heavy-edge criterion](heavy-core/README.md) proves Tuza's inequality if the edges in at least three triangles form a five-degenerate graph. The whole graph may have arbitrarily large degeneracy. Two independent finite checks support the written proof. No formal proof.

The [strict seven-degeneracy criterion](heavy-core/strict/README.md) gives $\tau\le2\nu-1$ for graphs with a triangle and no four-clique when the heavy edges form a seven-degenerate graph. It also constrains every triangle component left after an edge deletion in a first failure.

The [degree-seven deletion test](seven-core/README.md) extends the six-degeneracy theorem. In a first failure, the degree-seven vertices induce a matching and isolated vertices. Each has at least six neighbors of degree at least nine. The case of all seven-degenerate graphs remains open.

[Six-degenerate graphs](six-degenerate/README.md) satisfy the factor-two inequality. In an edge-minimal failure without isolated vertices, deleting all degree-five vertices must leave a nonempty graph of minimum degree at least seven.

[A two-stage repair](joint-repair/README.md) coordinates edge choices in one optimal configuration. Lean checks the construction and $1273\tau\le3378\nu$ from graph definitions. The [earlier switch argument](uniform-bound/README.md) includes an additive saving. A [separate review of a working paper shared by Ruilin Shi](joint-repair/comparison/shi-short-review.md) gives the stronger coefficient $13/5$. The [independent review of Theorem 41](external/shi-41/README.md) also supports $3462/1411$ for all finite simple graphs. The working paper is unrefereed. The review is agent-assisted and has no formal coverage.

The [triangle deletion theorem](connections/exposure/README.md) gives a specific reduction for any edge-minimal strict failure. One can choose a triangle for which each edge can be avoided by some maximum packing using both other edges. After deleting this triangle the remaining triangles form a single component under edge-sharing, with at most one additional edge on no triangle. Deleting any triangle leaves at most three components counting each such edge separately.

The [even cut theorem](connections/owner-covers/parity.md) gives a strict bound $2\tau(G)<|B|+\alpha(K)$ for nonempty $B$ under a contact load bound and a condition on how alternating four-cliques intersect. The [maximum packing examples](connections/owner-covers/exact-support.md) show that removing the intersection hypothesis can cost an additional $(1/2+o(1))\alpha(K)$, even when every optimal packing has the same support. These examples have $\tau/\nu\to3/2$. See the [parity review](connections/owner-covers/parity-review.md), [graph review](connections/owner-covers/exact-graph-review.md) and [probability review](connections/owner-covers/exact-probability-review.md).

The [random cut and matching argument](connections/owner-covers/adaptive.md) gives a strict factor-two bound if a maximum packing has no private pages and the triangles using exactly two packed edges have a triangle-free edge-intersection graph. The [mixed version](connections/owner-covers/mixed-repair.md) pays for groups with a common edge separately. See the [review and reproduction commands](connections/owner-covers/adaptive-review.md).

Choose any nonempty family of type 3 exceptional owners and type 2 exceptional owners having [two ordinary pages](connections/owner-covers/multiple.md) or [at least nine pairwise nonadjacent tips](connections/owner-covers/stars.md). Then $\tau(G)\le 2k+m-1$, where $k$ is the maximum packing size and $m$ counts unchosen exceptional owners. Thus at most one ineligible owner suffices for Tuza. An ordinary page has both its other edges unused by the packing. The independent tips can all lie in one star. In any counterexample every maximum packing needs at least two exceptional owners with at most 16 tips each, counting pageless owners as having zero tips. A [choice of cut](connections/owner-covers/free-gain.md) gives additional savings.

The [ordered](connections/owner-covers/layers.md) and [cyclic](connections/owner-covers/cyclic.md) packing changes can also handle owners with no residual pages. With suitable routes at every owner, even when the routes form cycles, the designated bases alone give $\tau=\nu$. There is no general guarantee that the required routes exist. A [tree example](connections/owner-covers/parity/README.md) rules out a stronger probability requirement for paying the remaining edges.

The [interaction criteria](connections/packing-units/interactions/README.md) prove the inequality with at most four exceptional packed triangles and for arbitrarily many with at most one cycle of unpaid demands per component. They also give a sharp deficit in the forest case and a packing-supported cover for certain graphs without four-cliques. The proofs have independent agent-assisted reviews and no formal verification.

The [map of ten approaches](connections/README.md) gives reductions, obstructions, independent reviews and open steps. [Reproduce the finite checks](connections/checks.md).

[Mixed covers in overlapping layers](connections/topology/mixed/README.md) treat an exceptional matching complex with up to nineteen shared colors at each step and some dense families. [Modified matching chains](connections/topology/chains/README.md) allow all colors to be shared if each occurs at most three times across exceptional components. Each proof requires an exact marking and structural assumptions on all layers.

[Two arbitrary terminal neighborhoods](two-terminals/README.md) are allowed above a diamond-free graph, with extensions to books and ordered overlaps. In a tight graph with nonadjacent terminals, one minimum cover contains every terminal edge used by one maximum packing.

Tuza’s inequality holds whenever some triangle edge cover has at most one cycle per connected component. The number of components, graph degrees and number of triangles on each edge are unrestricted. [Pseudoforest theorem, article and reviews](pseudoforest/README.md)

[Question R on vertex covers and rainbow matchings](rainbow-bound/README.md) has a negative answer. The formal disproof (🟩 Full · Lean 4.37.1) covers the abstract auxiliary question. Tuza’s original conjecture remains open because it permits additional cover choices.

[The sharp support bound](support-bound/README.md) shows that a triangle cover confined to the positive edges of a unique fractional optimum can cost arbitrarily close to four times the packing number. Unrestricted covers in this family satisfy Tuza’s inequality. Formal coverage is ⬜ None.

[Paired covers of four-clique cells](paired-covers/README.md) prove the inequality under an auxiliary independence condition and give strictness with external triangles under a maximum average degree bound.

[Two terminal stars](star-exchange/README.md) give a necessary condition on every minimum failure. Switching which spoke is used at a tip changes at least four edge indicators. The conditional theorem has 🟩 Full · Lean 4.37.1 coverage. The existence of a contradictory short exchange remains open.

At book number at most five, the common neighborhood of any triple in an edge-minimal counterexample satisfies a triangle boundary inequality at every maximum degree. A family of $t$ triangles omitting full tetrahedral boundaries has at least $6t/11$ singly covered edges. The clique complex of every subgraph of this neighborhood collapses to a graph. [Boundary theorem and six certificates](triple-neighborhoods/README.md)

At maximum degree eleven and book number five, an exact reduction excludes every edge in six four-cliques from a minimal counterexample. Each edge belongs to at most five four-cliques. [Argument and verification](high-codegree/five-four-cliques/README.md)

Every triangle in an edge-minimal counterexample of maximum degree at most eleven and book number at most five has at most three common neighbors. Thus the common neighbors of each edge induce a graph of maximum degree at most three. The proof uses the earlier result that four common neighbors would be independent. [Theorem and verification](high-codegree/three-common-neighbors/README.md) · [Earlier independence theorem](high-codegree/independent-four-pages/README.md)

Under the same bounds, distinct five-cliques share at most one vertex. The new case is two five-cliques sharing a four-clique, whose union can induce a six-clique missing one edge. [Five-clique intersections and certificates](high-codegree/six-minus-edge/README.md)

Under the same bounds each five-clique now contains at least four edges in five triangles. Distinct five-cliques share no edges, so their number is at most one quarter of the number of five-triangle edges. [Four-edge proof and verification](high-codegree/four-saturated/README.md)

The first step forced at least one such edge per five-clique. [Proof and finite verification](high-codegree/five-clique-saturated-edge/README.md)

For a single five-clique, a matching test characterizes the reductions obtained by packing clique triangles and exterior pages and buying both spokes of each packed page. It accepts 3,901 of the 5,725 possible contact patterns under the stated incidence bounds. [Criterion, obstructions and independent checks](high-codegree/five-clique-pages/README.md)

Two nonadjacent degree-eleven vertices with the same neighborhood cannot have a triangle there which every other common neighbor meets at exactly one vertex, assuming at most five triangles and five four-cliques per edge. [False-twin theorem and independent matching checks](high-codegree/false-twin-triangle/README.md)

At degree at most eleven and book number at most five, the edges contained in six four-cliques form a matching in every edge-minimal counterexample. Both endpoints have degree eleven. For every subgraph $H$, five times its number of four-cliques plus its number of retained tight edges is at most $4|E(H)|$. [Endpoint degrees and density theorem](high-codegree/tight-edge-matching/endpoint-degrees/README.md) [Matching theorem and verification](high-codegree/tight-edge-matching/README.md)

One can choose a spanning diamond in every four-clique, simultaneously keeping every edge in at most four chosen diamonds and each tight edge in at most three. [Diamond selection and verification](high-codegree/four-clique-diamonds/README.md)

Two incidence-disjoint paths can start at every tight edge and end at unmatched vertices, with at most four endings per vertex. At least one vertex in five is unmatched. Whenever a tight edge exists, some tight edge has two distinct unmatched pages with both spokes saturated. [Two-path theorem and checks](high-codegree/tight-page-expansion/two-paths/README.md) · [Earlier cut theorem](high-codegree/tight-page-expansion/README.md)

An asymmetric contact pattern between two private neighbors and the three opposite pages of a tight edge is impossible. This leaves thirteen signatures in the saturated-incidence bound. [Saturated-page exclusion](high-codegree/tight-page-85/README.md)

At a tight edge, the two private neighbors of an observer in the two-vertex part of the common neighborhood cannot partition the three opposite tips into contact sets of sizes one and two. [Forbidden common-neighbor partition and verification](high-codegree/tight-page-89/README.md)

The five common neighbors of an edge in six four-cliques must induce $K_{2,3}$ in an edge-minimal counterexample at maximum degree eleven and book number five. In particular, every edge of a five-clique lies in at most five four-cliques. [House exclusion and certificates](high-codegree/missing-path/README.md) · [Earlier two-shape theorem](high-codegree/missing-fork/README.md)

For every finite simple graph $G$, Tuza asks whether the minimum number $\tau(G)$ of edges meeting all triangles is at most twice the maximum number $\nu(G)$ of edge-disjoint triangles. [Primary statement](https://doi.org/10.1007/BF01787705) · [Tracking issue #343](https://github.com/ProgramComputer/open-math-research/issues/343) · [Eligibility and source checks](eligibility.md)

## Maximum degree eleven and book number four

Every finite simple graph of maximum degree at most eleven in which each edge belongs to at most four triangles satisfies Tuza’s inequality. The proof allows arbitrary intersections among the four-triangle edges. One independent reconstruction leaves only three triangle-containing endpoint links in a hypothetical minimal counterexample. A second reviewer checked the resulting four-center packing and cover on all 83,521 labelled configurations. Together with the independent-neighborhood case this proves the degree- and book-bounded theorem. [Theorem and computational proof](book-four-eleven/README.md) · [Independent incidence review](book-four-eleven/review-incidence/README.md) · [Independent four-center review](book-four-eleven/review-four-centers/README.md)

## Edges in five or more triangles

A seven-vertex block missing a paw also forces a reduction under the same bounds at its three centers. Together with the four-cycle exclusion, this limits the four common neighbors of a triangle to at most one induced edge in an edge-minimal counterexample at maximum degree eleven and book number five. [Missing-paw theorem and verification](high-codegree/adaptive-missing-paw/README.md)

A seven-vertex block whose missing edges form a four-cycle forces a packing–covering reduction when its three centers have degree at most eleven and all edges incident to them belong to at most five triangles. This eliminates one of the five six-edge common-neighbor graphs remaining at book number five. Two independent agent-assisted replays check the exterior domain, local costs, and adaptive transfer. [Four-cycle theorem and verification](high-codegree/adaptive-four-cycle/README.md)

Any six-clique forces an edge reduction when the maximum degree is at most eleven and the book number is at most five. The 592 possible exterior incidence patterns include vertices shared across several clique edges. The proof combines direct certificates, a choice of which center stars to mark, and the earlier fourteen-page theorem. Consequently an edge in five triangles has a four-clique-free common neighborhood in any minimal counterexample under these bounds. Cycling three assignments in a single five-triangle packing further excludes the unique eight-edge common graph. A weighted average of explicit packing and cover choices further rules out all three seven-edge shapes. At most six edges can occur among those five common neighbors. Every edge of such a counterexample therefore belongs to at most six four-cliques. [Elementary seven-vertex reduction](high-codegree/seven-minus-matching/README.md) · [Six-edge bound and computational proof](high-codegree/three-missing/README.md) At book number ten, reductions cover true twins with subquartic common graph and twelve-vertex blocks missing at most five edges. [Six-clique theorem and verification](high-codegree/six-clique-incidence/README.md) · [One-missing-page theorem](high-codegree/one-missing-page/README.md) · [Higher-codegree results](high-codegree/README.md)

## The independent-common-neighbor branch

The factor-two inequality holds for graphs of maximum degree at most eleven and book number at most four when the four common neighbors of each edge in four triangles are pairwise nonadjacent. This includes the $K_4$-free graphs under these two bounds. The proof leaves two possible links at a nonisolated vertex of an irreducible graph, then rules out both by marking three centers. A separate checker reconstructed 36,364 labelled configurations and verified the transported packings and covers. [Theorem, proof and replay](independent-codegree-four/README.md) · [Independent review](independent-codegree-four/review/README.md)

## Reviewed reductions

In an edge-minimal counterexample with maximum degree at most eleven and at most four triangles per edge, **the four common neighbors of any edge in four triangles induce a matching**. They can span zero, one, or two disjoint edges. The graph is also **$K_5$-free**.

- A three-vertex path plus an isolated common vertex forces a reduction. Requiring each root in an endpoint link to have a compatible opposite link reduces 1,743 types to four. These force three centers whose joint reduction covers all 1,792 labelled configurations. [Proof and replay](path-isolate/README.md) · [Compatibility review](path-isolate/review-pruning/README.md) · [Three-center review](path-isolate/review-triple/README.md)
- A five-clique forces an edge reduction. Two incident clique edges without exterior common neighbors give an immediate packing and cover. Otherwise any clique edge with an exterior common neighbor has a single two-triangle core certificate that works on each side where the singleton test fails. The independent check verified all 200,088 endpoint patterns. [Proof and replay](five-clique/README.md) · [Independent review](five-clique/review/README.md)
- For a four-vertex path, fourteen core certificates suffice. The independent check reconstructed 2,395 maximal profiles on all 256 coordinates and tested 5,736,025 ordered pairs. [Proof and replay](path-four/README.md) · [Independent review](path-four/review/README.md)
- For a three-leaf star, a reduction may mark all three central vertices. The final core certificate handles all 36 triples left by the two-center families. [Proof and replay](star/README.md) · [Independent review](review/star-peer-review.md)
- For a four-cycle, six explicit core certificates handle the admissible private neighborhoods. A separate computation reconstructed all 157 maximal profiles on the full set of 256 boundary values and verified all 24,649 ordered pairs against those six certificates. [Proof and replay](four-cycle/README.md) · [Independent review](four-cycle/review/README.md)
- For a paw, the reduction uses the endpoint link components containing the opposite endpoint. Each can have up to six private vertices, and other components may remain. Some cases use a private vertex and a common edge to form an extra packed triangle. [Proof and replay](paw/README.md) · [Independent review](review/paw-peer-review.md)
- If an edge has four common neighbors inducing a diamond, and each endpoint's link component containing the opposite endpoint has at most six private vertices, the two sets of spokes into those components reduce. Every edge of the ambient graph must be in at most four triangles. The endpoint condition holds for maximum degree eleven. Two explicit core packings handle all 3,620 admissible side patterns. [Proof and reproduction](diamond-neighborhood.md) · [Independent review](review/diamond-independent-review.md)
- Under the same triangle bound, if $x$ has octahedral link and its degree-eleven neighbor $u$ has connected link, then $\lbrace u\rbrace$ or $\lbrace x,u\rbrace$ reduces. The independent audit covers all 111,448 admissible contact patterns, including 716 patterns represented by 56 residual orbits. [Proof and reproduction](octahedral-neighbor.md) · [Independent review](review/octahedral-independent-review.md)

The [current investigation](next-step.md) concerns edges in five or more triangles after completion of the book-four proof. An induced double-star in a link gives a one-center reduction, which forces an additional edge in certain sparse neighborhoods. [Double-star proof and computation](double-star-link/README.md) · [Independent check](double-star-link/review/README.md) A [failed arbitrary-pair approach](codegree-four-obstruction.md) illustrates the role of the structural hypotheses. [Verification record](verification.json)

## Subcubic replication

The [8,095-graph census](subcubic-links.md) replicated both the three non-WKE graphs and a degree-eleven consequence already in Kandasamy’s supplementary text. Tsujimura subsequently reported a stronger density bound. We stopped work on the subcubic case when the source comparison established this overlap. [Kandasamy’s pinned verification archive](https://github.com/Amkan2026/tuza-degree-ten/blob/01fbd3dac21424435d132a737767ddbe94157d19/archive/verification.zip) · [Tsujimura, arXiv:2611.11128v2, Theorem 1.1 and §1.1](https://arxiv.org/html/2611.11128v2#S1)

## Reproduce the core computation

Python 3.10 or later is sufficient. Build `geng` from the pinned nauty source revision in `verification.json` with `./configure --enable-tls` and `make -j2 geng`, or supply a compatible installed `geng`. Then run from the repository root:

```sh
python3 topics/tuza/code/link_census.py --geng /absolute/path/to/geng --max-order 11 --output-dir topics/tuza/results
python3 topics/tuza/code/petersen_pair.py --output topics/tuza/results/petersen-pair.json
python3 topics/tuza/code/reduction_search.py > topics/tuza/results/codegree-four-blocks.json
```

The computation depends on nauty's graph enumeration for completeness. Its WKE decisions and certificates use exact integer operations. No Lean or Rocq verification of the classification or graph theorem is available.

[Complete-graph pair obstruction](complete-pair-obstruction.md): a written counting argument shows that no pair of vertices in $K_n$ is reducible for $n\geq12$. It includes packings using triangles outside the marked set. The [independent counting review](review/complete-pair-review.md) passed.

## Independent octahedral audit

```sh
python3 topics/tuza/review/octahedral-independent-check.py --geng /absolute/path/to/geng
```

The standalone checker imports no submitted search code. It verifies all six-vertex private graph classes against all 32,768 labeled graphs, then replays reductions on all 111,448 admissible contact patterns. See the [review](review/octahedral-independent-review.md) for exact scope and source/build limits.

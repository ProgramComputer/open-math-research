# Deletion groups for Tuza’s inequality

The [matching transfer results](transfer/README.md) give sufficient conditions for a factor-two cover after adding a vertex and restoring a matching. They also give a twenty-triangle packing where a linear test fails but a direct choice of edges succeeds. These are reviewed partial results without formal verification.

**Local theorem.** In any minimal counterexample, delete any one vertex. Mark the centers of odd wheels in what remains. Repeatedly mark the last vertex of a triangle with two marked vertices. [Theorem 1](marking.md) shows that every vertex must become marked. [Independent agent-assisted review](marking-review.md) passed.

[Corollaries 9 and 10](marking.md#5-iterating-the-local-condition) give a polynomial-time sufficient test for Tuza’s inequality. Delete the unmarked group in the original graph and repeat, possibly changing the exceptional vertex. If the groups exhaust the graph, the inequality holds. In particular, one exceptional vertex suffices if every triangle in the remaining graph has two or more vertices with bipartite neighborhoods there.

Run `python3 -B check_marking.py` here using Python 3 with assertions enabled. The [checker](check_marking.py) compares the largest admissible group with direct subset tests on all 1,024 labeled five-vertex graphs. It also checks the separating example for 2, 3, 5 and 10 copies. Expect five `PASS` lines. The proof is independent of these examples.

## Packing away from one vertex

The [common head set theorem](apex/README.md) proves $\tau(G)\le2\nu(G)$ when every member of a maximum packing either lies in a set $U$ with pages on all three edges, or meets $U$ in a single edge with pages only on that edge and at least one such page. It allows unrelated page tips.

The [unused-vertex theorem](apex/README.md) proves the inequality when some maximum packing misses a vertex with at least two neighbors in every packed triangle. Internal and external triangles can occur in the same packing. The proof uses local exchanges and a bipartite graph of the remaining demands.

## Equality for successive groups

[Theorem 1 and Corollary 2](joint-local.md) extend the marking condition to a first failure of the inequality **together with** the proposed classification of equality. In particular, if deleting unmarked groups exhausts the graph, then equality holds exactly when every triangle component is a four-clique. The inequality still follows if deleting one more edge or the edges of one triangle first makes the test succeed. See [the source comparison](sources.md) for Ruilin Shi’s joint assertion.

The proof first handles [two bipartite links per base triangle](two-equality.md) using a [missing-spoke exchange](missing.md). The [independent agent-assisted review of this step](two-equality-review.md) passed. The text now defines terminal exchanges explicitly, records both numerical conclusions of Lemma 3, specifies the switch in Lemma 6 and distinguishes the cone before and after restoring a spoke. The [independent review of the general transfer](joint-local-review.md) also passed. The proof now separates the one-spoke classification tests from the two-spoke saving and uses the reviewer’s direct argument when there is no exception. The shorter transfer in that report is optional. No Lean or Rocq proof.

Run `python3 -B two-audit-small.py` with Python 3.10 or later and assertions enabled. The [finite test](two-audit-small.py) checks 132,352 eight-vertex graphs meeting one of the two-link hypotheses, with 4,625 equality cases under the first hypothesis. It also exercises the local switches. Expect `PASS`. This checks examples of the intermediate theorem, while the general result rests on the written proof.

## Deleting an edge by inspecting two links

At each endpoint of an edge, form the link after deleting the other endpoint. If their union is bipartite, delete the edge. The [edge deletion theorem](peeling.md) proves the joint assertion for every subgraph if the process removes all triangles. It also allows group deletions. The inequality alone still holds if one extra edge or one triangle must be removed first. Proposition 2 gives an infinite family where the edge rule succeeds and both the group rule and the single-link matching test stall.

The proof compares [two exact reductions](paired-links.md). In a first failure of the joint assertion, two bipartite reduced links at an edge would have [edge-disjoint perfect matchings](simultaneous.md). No two minimum vertex covers of the links could together cover their common vertices. A [separate example](parity-obstruction.md) shows that for such incompatible covers one extra payment can be unavoidable for **every** packing confined to the two centers. Its global packing and covering numbers coincide.

Independent agent-assisted reviews cover the [matching argument](paired-review.md) and the [edge deletion rule and obstruction](peeling-review.md). To check the small separation examples, run `python3 -B check_peeling.py` here. The [expected counts](peeling.md#4-small-checks) cover both link types. No Lean or Rocq proof.

## Deleting one edge before a vertex order

Delete at most one edge of a graph. Then successively remove vertices whose current links are bipartite. If every remaining triangle component has packing number at most two, [Corollary 2](first-core.md#2-one-edge-before-a-vertex-order) gives Tuza's inequality in the original graph, with equality exactly when every triangle component is a four-clique or a five-clique. This includes the initial pair criterion below.

In a first failure of the joint assertion, deleting any triangle leaves a subgraph with $\tau=2\nu-1$ and $\nu\ge3$. Packing inside edge-disjoint four-cliques and five-cliques supplies at most $\nu-2$ triangles in this subgraph. The [bipartite link reduction](bipartite-core.md) and [extension to components and odd cycles](cycles.md) let us choose the subgraph so that each link component contains an odd cycle and is itself no cycle of length at least five. The existence of such an obstruction remains open.

### What a smallest exceptional graph would require

In a smallest exceptional graph under the hereditary joint assertion, [every link component has at least five vertices](small-components.md). The argument first shows that [at least three edges of any four-clique or five-clique must lie on outside triangles](exposure.md). It then excludes [triangular components](triangle-component.md), [complete components of order four](four-component.md) and the other connected cases on four vertices.

The [matching reduction](matching-core.md) also rules out every triangle-free component with a perfect matching whose deletion leaves a bipartite graph, including every triangle-free cubic component with a proper three-edge-coloring. This restriction applies to the chosen component even if a different component of the same link contains triangles.

[Independent agent-assisted review and reproduction instructions](link-review.md) cover all five arguments. The text now specifies the selected component, the one-edge case, the meaning of an external edge and which remainder admits each payment. No Lean or Rocq proof.

### Can two edges meet every maximum packing?

In a smallest exceptional graph, [any two edges can be avoided simultaneously](no-blocking-pair.md). Also [every triangle belongs to a maximum packing](triangle-deficit.md), and its three edges occur together in some minimum triangle cover. The argument uses [a restriction on deleting three edges](removal.md).

Shi asks the question for the graph left after deleting a triangle in a first failure of the joint assertion. That remainder need not be minimal for exceptionality. [If it has a blocking pair](shi-pair-core.md), deleting the pair still leaves an exceptional graph, conditional on the four cited inputs from Shi. The question in this setting remains open.

The [independent agent-assisted review](extension-review.md) checked the revised count allowing two five-cliques to share an edge. The isolated unit count now precedes Lemma 2. Run `python3 -B check_extensions.py` here with assertions enabled to reproduce the local checks. These tests do not reproduce Shi’s computational results. No Lean or Rocq proof.

### Deleting any part of a star

[Theorem 1](star-deletion.md) shows that deleting any nonempty set of edges incident with a single vertex of a [smallest exceptional graph](exposure.md) leaves slack $2\nu-\tau$ of at least two. In particular, deleting $d$ such edges costs at most $\lfloor(d-1)/2\rfloor$ packing triangles. See the [independent agent-assisted review](star-review.md). No Lean or Rocq proof.

Run `python3 -B check_star.py` here with Python 3.10 or later and assertions enabled. Expect `PASS 793 matching tests`. The [checker](check_star.py) tests the local packing choices. The argument for arbitrary stars is on paper.

### A test on arbitrary matchings in a link

**Strict endpoint theorem.** Choose any vertex of a [smallest exceptional graph](exposure.md) under the hereditary joint assertion. Take a nonempty matching $M$ in its link. Delete $M$ and discard all edges touching no endpoint of $M$. The remaining graph requires [a vertex cover](strict-endpoint.md) of size at least $|M|+1$, even if it still contains triangles.

The [comparison with the twelve proposed supports](core-comparison.md) explains the earlier results of AI Math Experiments for the same core in a first failure. In particular, that work already gave pair avoidance, minimum degree five and an exclusion for links with two hubs. Shi proved the strict matching test for the first failure itself. The result here concerns the smaller graph with cover number $2\nu-1$. It does not exclude all such graphs.

The proof uses the [five-clique exposure theorem](five-exposure.md) and the [classified remainder exclusion](no-classified-endpoint.md). It then [recovers the support](full-support.md), [excludes unavoidable edges](unavoidable-endpoint.md) and [rules out the last shapes](strict-endpoint.md). See the independent agent-assisted reviews of [exposures](exposure-review.md) and [strictness](strict-review.md). The latter records the correction when the center lies inside the remaining component. Run `python3 -B check_exposures.py` and `python3 -B check_strict.py` here with Python 3 and assertions enabled for the finite checks. No Lean or Rocq verification.

**Earlier steps.** Take a matching in any link of the smallest exceptional graph. Delete the matching, then discard all edges with neither endpoint on the matching. The remaining graph [requires at least as many vertices to cover its edges as there were matched pairs](weak-endpoint.md).

The cost is [strictly larger](residual-endpoint.md) for every nonempty matching in one link component that leaves that component triangle-free upon deletion. This includes every nonempty matching when the component was already triangle-free. [Two examples](endpoint-review.md) explain why checking only maximum matchings can miss a violation. The independent agent-assisted review caught a missing case when the support was a wheel and the link met only its rim. Section 5 now treats that case. Run `python3 -B check_endpoints.py` here with assertions enabled for the examples and finite checks. No Lean or Rocq proof.

The [independent agent-assisted review](core-review.md) explains the reduction to a star of attachments, incorporated in Lemma 5. It includes [reproducible local checks](core-review.md#reproducible-local-checks). No Lean or Rocq verification.

## One initial pair and successive bipartite links

Suppose two distinct vertices each have a bipartite link after deleting the other. Once both are gone, suppose we can empty the graph by deleting one vertex at a time with bipartite link in the current graph. Then [Tuza's inequality holds](pair-elimination.md), with equality exactly for four-clique triangle components. This allows the two initial bipartitions to disagree. It covers the [earlier obstruction](parity-obstruction.md).

* Without the initial pair, [the classification one below equality](near-elimination.md) gives $\tau=2\nu-1$ exactly for nonempty triangle support consisting of triangles sharing an edge or a wheel on a five-cycle.
* For any first failure and a pair as in the [simultaneous matching theorem](simultaneous.md), delete the two centers and any two edge-disjoint perfect matchings in their reduced links, one in each. The [remainder](paired-remainders.md) must be one below equality. No edge is used by every maximum packing of this remainder.

* For this remainder $R$, every collection of edge-disjoint four-cliques and five-cliques supplies at most $\nu(R)-2$ triangles packed inside the cliques. The [clique-rank proof](paired-rank.md) shows why deleting two edges cannot leave only classified components. The [separate review](paired-rank-review.md) identified a missing case in the first classification. The revised proof treats a five-clique missing one edge explicitly.

The [independent agent-assisted review](remainders-review.md) includes a [reproducible enumeration](remainders-review.md#reproducible-finite-check) on seven labeled vertices. No Lean or Rocq verification. Iterating the pair rule would need further control of remainders one below equality.

## A triangle that all maximum packings must use edge by edge

Consider a first failure of Ruilin Shi's [joint assertion](joint-local.md#1-marking-at-equality). For adjacent vertices $x,z$, suppose that the link of $x$ after deleting $z$ is bipartite. Suppose also that some maximum matching in it contains an edge whose two ends see $z$. Delete $x$ and the other matching edges to get $F$. The retained edge and $z$ give a triangle $S$.

* In $F$, [each edge](markers.md) of $S$ is used by every maximum triangle packing. Deleting any one of them gives a graph $R$ with $\tau(R)=2\nu(R)-1$.
* Any collection of edge-disjoint four- and five-cliques in $F$ can supply at most $\nu(F)-3$ packed triangles **inside** the cliques. The [rank proof](marker-cliques.md) uses a [covering lemma](clique-cover.md) for triangles outside the collection. In particular no edge belongs to every maximum packing of $R$. If two edges together meet every such packing, deleting both again gives a graph one below equality.
* After deleting all three edges of $S$, if the packing number drops by just one and two triangle components remain unclassified, the [two-component argument](marker-pair.md) forces a pair of unavoidable edges with distant endpoints in one of them.

These are conditional obstructions. They do not exclude all pairs or settle the joint assertion. The [first agent-assisted review](marker-review.md) found two faulty counts and a missing conflict in the initial rank proof. The revision uses the reviewer's four-clique replacement and a different argument for a single tip on the free bases. An [independent recheck](marker-recheck.md) passed. The revised proof separates the four inputs, defines forcing and explains the spare payment. In the two-component argument, Lemma 3 now states the proper-subgraph condition and the distance argument allows an absent terminal. No Lean or Rocq verification.

## Equality when one vertex meets every odd wheel

If deleting $z$ leaves every neighborhood bipartite, then $\tau=2\nu$ exactly when every triangle component is a $K_4$. Two triangles are in the same component if they are connected by a chain of triangles sharing edges. [Theorem 1 and Corollary 2](equality.md) also give the inequality if one must delete, in addition to $z$, one edge or the three edges of one triangle. The equality conclusion does not extend to that case. For example, $K_5$ has $\tau=4$ and $\nu=2$, and deleting a vertex and one further edge suffices.

The [independent agent-assisted review](equality-review.md) passed. The revised proof specifies which remainders use the even-cover argument, separates the two uses of Lemma 4, clarifies the restoration in Lemma 8 and includes the reviewer’s endpoint examples. No Lean or Rocq verification. Run `python3 -B equal-audit-small.py` here with Python 3.10 or newer, assertions enabled. The [independent test](equal-audit-small.py) checks all $2^{21}$ labeled graphs on seven vertices at a fixed exceptional vertex. Expect 14,150 equality graphs containing a triangle under the first hypothesis, then `PASS` after the local exchange checks.

## Further restrictions on a first failure

* [Common neighbors after two deletions](after-center.md). If $x$ has bipartite link after deleting $z$, then $xz$ must be an edge of any first failure. In the graph without $x,z$ the same marking process must reach every common neighbor. In particular the inequality holds if every link after those two deletions is bipartite and the link of $x$ after deleting just $z$ is bipartite. [Independent review](after-review.md).
* [Changing links at both endpoints](activation.md). In $H=G-z$ consider edges whose endpoints both have nonbipartite links in $H$. If deleting any common neighbor makes both endpoint links bipartite, then Tuza’s inequality holds. [Independent review](activation-review.md).
* [Changing just one link](asymmetric.md). For each such edge in $H$, require at most two common neighbors. For each of them, deleting that neighbor must make at least one endpoint link bipartite. Which endpoint works may depend on the deleted neighbor. This includes the preceding test by [Lemma A](activation.md). [Independent review](asymmetric-review.md).

The reviews are agent-assisted. Only the examples use computations. The [52-vertex example](asymmetric.md#7-why-the-asymmetric-hypothesis-changes-the-test) distinguishes the last condition from the earlier tests. A [13-vertex illustration](asymmetric-review.md#a-small-illustration-of-why-the-endpoint-may-vary) explains why allowing the endpoint to vary matters.

### Example checks

Use Python 3.10 or newer with assertions enabled. No external packages are needed. Run from this directory.

~~~sh
python3 -B activation-test.py
python3 -B asymmetric-test.py
python3 -B checks/example.py
python3 -B checks/expanded.py
python3 -B checks/glued.py
python3 -B checks/wheels.py
~~~

The [first check](activation-test.py) counts 376,949 profiles for 29 vertices. The [second](asymmetric-test.py) counts 1,384,659 weighted profiles at shared centers and 45 two-deletion tests on 52 vertices. The independent checks cover [five sizes of the two-deletion example](checks/example.py), [24,650 tests on expanded links](checks/expanded.py), [the 52-vertex graph](checks/glued.py) and [the 13-vertex illustration](checks/wheels.py). Expect positive minimum surpluses in the expanded and glued link tests. The last script reports all 13 exceptions checked.

## Earlier special cases

In both results $G$ is a finite simple graph. We delete a single vertex $z$, place a condition on $G-z$, then prove $\tau(G)\le2\nu(G)$ for the original graph with **arbitrary** neighbors of $z$. Here $\tau$ is the least number of edges meeting all triangles and $\nu$ is the largest number of edge-disjoint triangles.

* [An independent set meets every triangle of the deletion](protected.md). Equivalently the remaining vertices split into a triangle-free induced graph and an independent set. The supports of the independent neighbors of $z$ are unrestricted. See the [independent review](protected-review.md).
* [Every neighborhood in the deletion is bipartite](odd-wheel.md). Equivalently $z$ belongs to every odd wheel of $G$. It can be a rim vertex or a center. See the [independent review](odd-wheel-review.md).

The proof in each case compares the cover cost after restoring a deleted edge with the packing size when a different edge is deleted in its place. Equality in the bounds propagates both pieces of information through the next matching reduction.

**Formal verification.** ⬜ None. These are partial results on [Tuza's conjecture](https://doi.org/10.1007/BF01787705). The unrestricted question remains open in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

See the [scope and source comparisons](sources.md). The [earlier argument](restricted.md) required a local matching criterion and permitted at most three exceptions. The first theorem above supersedes that restriction.

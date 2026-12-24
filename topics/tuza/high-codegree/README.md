# Local reductions beyond book number four

A reduction consists of marked edges, a packing and selected edges that cover every triangle on those marked edges, contain all spent unmarked edges and cost at most two per packed triangle. These results identify configurations excluded from an edge-minimal counterexample to Tuza’s inequality. The degree-eleven case with unrestricted book number remains open in the sources searched. Formal verification for all results is **⬜ None**. [Tuza’s statement](https://doi.org/10.1007/BF01787705) · [Puleo’s framework](https://doi.org/10.1016/j.ejc.2015.03.006) · [Source screen](../eligibility.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

At maximum degree eleven and book number five, an exact reduction excludes every edge in six four-cliques from a minimal counterexample. Each edge belongs to at most five four-cliques. [Argument and verification](five-four-cliques/README.md)

Under those bounds each triangle belongs to at most three four-cliques. Hence the common neighbors of every edge induce a graph of maximum degree at most three. [Proof and independent checks](three-common-neighbors/README.md)

Distinct five-cliques share at most one vertex in a minimal counterexample of maximum degree at most eleven and book number at most five. All eleven exterior incidence patterns of a six-clique missing one edge give reductions. [Five-clique intersection theorem](six-minus-edge/README.md)

Under the same bounds each five-clique now contains at least four edges in five triangles. Distinct five-cliques share no edges, so their number is at most one quarter of the number of five-triangle edges. [Four-edge proof and verification](four-saturated/README.md)

The first step forced at least one such edge per five-clique. [Proof and finite verification](five-clique-saturated-edge/README.md)

For a single five-clique, a matching test characterizes the reductions obtained by packing clique triangles and exterior pages and buying both spokes of each packed page. It accepts 3,901 of the 5,725 possible contact patterns under the stated incidence bounds. [Criterion, obstructions and independent checks](five-clique-pages/README.md)

At degree at most eleven and book number at most five, the edges contained in six four-cliques form a matching in every edge-minimal counterexample. Both endpoints of every such edge have degree eleven. At least one vertex in five lies outside the matching. [Matching theorem](tight-edge-matching/README.md) · [Endpoint degrees](tight-edge-matching/endpoint-degrees/README.md) · [Two-path bound and saturated pages](tight-page-expansion/two-paths/README.md)

The zero-and-two private contact pattern at a saturated page is excluded, leaving thirteen signatures in the saturated-incidence bound. [Theorem and verification](tight-page-85/README.md)

At a tight edge, the two private neighbors of an observer in the two-vertex part of the common neighborhood cannot partition the three opposite tips into contact sets of sizes one and two. [Forbidden common-neighbor partition and verification](tight-page-89/README.md)

The five common neighbors of an edge in six four-cliques must induce $K_{2,3}$ in an edge-minimal counterexample at maximum degree eleven and book number five. In particular, every edge of a five-clique lies in at most five four-cliques. [House exclusion and certificates](missing-path/README.md) · [Earlier two-shape theorem](missing-fork/README.md)

| Configuration | Reviewed conclusion |
|---|---|
| [Five common neighbors span at most six edges](three-missing/README.md) | Weighted packings exclude all three seven-edge common graphs left by the earlier clique and seven-vertex reductions. |
| [Seven-vertex block missing a four-cycle](adaptive-four-cycle/README.md) | Adaptive packing and cover choices eliminate one of the five remaining six-edge common graphs at maximum degree eleven and book number five. |
| [Seven-vertex block missing a paw](adaptive-missing-paw/README.md) | Adaptive packing excludes the second six-edge common graph with a universal vertex and gives the triangle corollary for four common neighbors. |
| [Arbitrary six-clique at book number five](six-clique-incidence/README.md) | Every six-clique forces a reduction at maximum degree eleven. The five common neighbors of an edge in five triangles must therefore be four-clique-free in an edge-minimal counterexample under these bounds. |
| [Seven-clique missing two independent edges](seven-minus-matching/README.md) | Cycling three centers in one five-triangle packing excludes the unique eight-edge graph on the five common neighbors of an edge in a minimal counterexample under these bounds. |
| [Six-clique with distinct exterior pages](six-clique-pages/README.md) | If all fifteen pages are present and the six center degrees are at most eleven, all six stars reduce by a direct construction. A missing-page inequality extends the result to partly filled cliques. |
| [Six-clique with exactly one missing exterior page](one-missing-page/README.md) | One missing page is allowed even when all six center degrees are eleven. Six explicit packing and cover templates suffice after single-center reductions. |
| [Adjacent true twins with ten subquartic common neighbors](subquartic-twins/README.md) | Both stars reduce whenever the common graph has maximum degree at most four. A second implementation reconstructed certificates for all 108,376 isomorphism classes. |
| [Twelve vertices missing at most five edges](dense-block/README.md) | If the ambient maximum degree is at most eleven, the whole block reduces. Eighteen internal packed triangles suffice. A boundary-size formulation also applies without a global degree hypothesis. |

At maximum degree eleven, an edge with ten common neighbors joins true twins. The last two rows handle sparse and nearly complete common graphs, respectively. In the intermediate range even the graph obtained by deleting a six-edge path from a twelve-clique defeats the proposed rule of charging every possible exterior edge to an internal packing. Its internal triangle packing number is 18 and its triangle edge-transversal number is 25. The structural question for that method is how many exterior edges must actually be selected. [Obstruction and independent check](dense-block/review/README.md)

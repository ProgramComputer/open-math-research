# Local reductions beyond book number four

A reduction consists of marked edges, a packing and selected edges that cover every triangle on those marked edges, contain all spent unmarked edges and cost at most two per packed triangle. These three results identify configurations excluded from an edge-minimal counterexample to Tuza’s inequality. The degree-eleven case with unrestricted book number remains open in the sources searched. Formal verification for all three results is **⬜ None**. [Tuza’s statement](https://doi.org/10.1007/BF01787705) · [Puleo’s framework](https://doi.org/10.1016/j.ejc.2015.03.006) · [Source screen](../eligibility.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

| Configuration | Reviewed conclusion |
|---|---|
| [Six-clique with distinct exterior pages](six-clique-pages/README.md) | If all fifteen pages are present and the six center degrees are at most eleven, all six stars reduce by a direct construction. A missing-page inequality extends the result to partly filled cliques. |
| [Adjacent true twins with ten subquartic common neighbors](subquartic-twins/README.md) | Both stars reduce whenever the common graph has maximum degree at most four. A second implementation reconstructed certificates for all 108,376 isomorphism classes. |
| [Twelve vertices missing at most five edges](dense-block/README.md) | If the ambient maximum degree is at most eleven, the whole block reduces. Eighteen internal packed triangles suffice. A boundary-size formulation also applies without a global degree hypothesis. |

At maximum degree eleven, an edge with ten common neighbors joins true twins. The last two rows handle sparse and nearly complete common graphs, respectively. In the intermediate range even the graph obtained by deleting a six-edge path from a twelve-clique defeats the proposed rule of charging every possible exterior edge to an internal packing. Its internal triangle packing number is 18 and its triangle edge-transversal number is 25. The structural question for that method is how many exterior edges must actually be selected. [Obstruction and independent check](dense-block/review/README.md)

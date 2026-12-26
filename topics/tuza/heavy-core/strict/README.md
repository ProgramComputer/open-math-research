# A strict packing bound from heavy edges

**Reviewed partial theorem · ⬜ None.** No Lean or Rocq verification. The [general conjecture](https://github.com/ProgramComputer/open-math-research/issues/343) is open.

Let $G$ be a finite simple graph with at least one triangle and no four-clique. Form $H$ on the same vertices from edges in at least three triangles. If every nonempty subgraph of $H$ has a vertex of degree at most seven, then

$$
\tau(G)\le2\nu(G)-1.
$$

Here $\tau$ is the fewest edges meeting all triangles and $\nu$ is the largest number of edge-disjoint triangles. The strict saving matters because deleting a single edge from an edge-minimal failure of Tuza's inequality must leave equality. In each remaining triangle component there must be a four-clique or a subgraph of minimum degree eight consisting of edges still in at least three triangles.

The [proof and reproduction instructions](strict.md) reduce the analysis of links of arbitrary order to paths and at most eight vertices of degree at least three. At eight such vertices, only two links survive the test. The [source comparison](sources.md) credits Puleo, Eriksson and Shi, including Shi's earlier census covering both links. The [independent review](review/README.md) records an independent enumeration, the corrected subdivision argument and exact correspondence with Shi's lists. ProgramComputer used OpenAI Codex for investigation, writing and independent agent-assisted review.

For the corresponding criterion without a four-clique restriction see the [five-degeneracy result](../README.md).

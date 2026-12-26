# One vertex beyond an independent triangle transversal

The [one-vertex theorem](protected.md) now removes the support restriction. This page preserves the earlier proof and its structural lemmas.

**Reviewed partial theorem for [Tuza's conjecture](https://doi.org/10.1007/BF01787705).** Delete one vertex $z$ of a finite simple graph $G$. Suppose the remaining vertices split into a triangle-free induced graph on $A$ and an independent set $S$. For each neighbor $t$ of $z$ in $S$, consider the graph induced by the neighbors of $t$ in $A$. If all but at most three of these graphs are bipartite or have maximum degree at most two, then

$$
\tau(G)\le2\nu(G).
$$

Here $\tau$ is the minimum number of edges meeting all triangles and $\nu$ is the maximum number of edge-disjoint triangles. The exception count concerns only neighbors of $z$ in $S$. The theorem permits four-cliques, unbounded degree and arbitrarily many vertices in either part.

The difficulty is that adding $z$ can destroy the bipartite neighborhoods used in the usual matching proof. A failed reduction would leave equality in two smaller graphs that differ by just two edges at $z$. We exploit this simultaneous equality to force four distinct exceptions.

1. [Reduction through Proposition 8](proof.md) constructs the two graphs. Target 1 there has no support hypothesis and remains open.
2. [Theorem 9 and Lemmas 10–13](core.md) deal with bipartite supports.
3. [Theorem 14 and Corollary 15](support.md) give a matching criterion and the stated consequence, including supports with odd cycles.

See the [source comparison](sources.md), [independent mathematical review](review.md) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). The general conjecture remains open.

**Formal verification.** ⬜ None. This is a written proof.

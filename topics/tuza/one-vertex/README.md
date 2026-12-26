# Two extensions by one vertex

In both results $G$ is a finite simple graph. We delete a single vertex $z$, place a condition on $G-z$, then prove $\tau(G)\le2\nu(G)$ for the original graph with **arbitrary** neighbors of $z$. Here $\tau$ is the least number of edges meeting all triangles and $\nu$ is the largest number of edge-disjoint triangles.

* [An independent set meets every triangle of the deletion](protected.md). Equivalently the remaining vertices split into a triangle-free induced graph and an independent set. The supports of the independent neighbors of $z$ are unrestricted. See the [independent review](protected-review.md).
* [Every neighborhood in the deletion is bipartite](odd-wheel.md). Equivalently $z$ belongs to every odd wheel of $G$. It can be a rim vertex or a center. See the [independent review](odd-wheel-review.md).

The proof in each case compares the cover cost after restoring a deleted edge with the packing size when a different edge is deleted in its place. Equality in the bounds propagates both pieces of information through the next matching reduction.

**Formal verification.** ⬜ None. These are partial results on [Tuza's conjecture](https://doi.org/10.1007/BF01787705). The unrestricted question remains open in [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343).

See the [scope and source comparisons](sources.md). The [earlier argument](restricted.md) required a local matching criterion and permitted at most three exceptions. The first theorem above supersedes that restriction.

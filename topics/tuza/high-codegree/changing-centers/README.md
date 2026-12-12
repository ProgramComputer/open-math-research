# Changing centers at the missing-fork obstruction

**Local theorem.** Let $G$ be a finite simple graph with maximum degree at most eleven and book number at most five. Suppose two adjacent vertices have the two induced neighborhoods specified in the [fixed-center obstruction](../fixed-center-obstruction/proof.md). Then $G$ has a packing–cover reduction with every marked edge incident to one of the two original centers or to their common neighbor numbered $2$. Edges between the private neighborhoods and connections to the rest of the graph may vary.

For exactly this pair of neighborhoods, the earlier 29-vertex example defeats every reduction that marks only edges of the two original stars or edges in five triangles. Exposing one additional star suffices for every completion. The [proof](proof.md) explains why omitted edges cannot invalidate a certificate. This is a partial result toward the degree-eleven, book-five case of Tuza’s conjecture. [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

[The full missing-fork exclusion](../missing-fork/README.md) extends this conclusion to every pair of exterior neighborhoods in an edge-minimal counterexample.

**Formal verification.** ⬜ None. The [exact checker](verify.py) uses the Python standard library. [Verification record](verification.md)

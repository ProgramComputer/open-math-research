# Tuza triangle packing–covering inequality

For a finite simple graph, Tuza asks whether the minimum number of edges
meeting every triangle is at most twice the maximum number of edge-disjoint
triangles. The reviewed book-four theorem proves the inequality when the maximum degree is at most eleven and each edge lies in at most four triangles.

The [finite Ramsey bound](ramsey-cover/README.md) extracts a triangle-free graph from any rational fractional triangle cover. Lean checks this finite witness. On paper it gives a saving of optimal order $\sqrt{x\log x}$ relative to twice the fractional packing number $x$. Controlling the loss to integral packing remains open.

The [supported marking theorem](supported-marking/README.md) constructs a cover inside any maximum packing of a four-clique-free graph. Its size is at most $3k-a-r$, where $k$ is the packing size and $a,r$ count members with at least one and at least two pages, respectively. Lean verifies the estimate and the factor-two consequence when $a+r\ge k$.

The [degree-seven deletion test](seven-core/README.md) extends the six-degeneracy theorem. In a first failure, the degree-seven vertices induce a matching and isolated vertices. Each has at least six neighbors of degree at least nine. The case of all seven-degenerate graphs remains open.

[Six-degenerate graphs](six-degenerate/README.md) satisfy the factor-two inequality. In an edge-minimal failure without isolated vertices, deleting all degree-five vertices must leave a nonempty graph of minimum degree at least seven.

[A two-stage repair](joint-repair/README.md) coordinates edge choices in one optimal configuration. Lean checks the construction and $1273\tau\le3378\nu$ from graph definitions. The [earlier switch argument](uniform-bound/README.md) includes an additive saving. A [separate review of a working paper shared by Ruilin Shi](joint-repair/comparison/shi-short-review.md) gives the stronger coefficient $13/5$. The full reported $3462/1411$ remains under review.

Tuza’s inequality holds whenever some triangle edge cover has at most one cycle per connected component. The number of components, graph degrees and number of triangles on each edge are unrestricted. [Pseudoforest theorem, article and reviews](pseudoforest/README.md)

[Question R on vertex covers and rainbow matchings](rainbow-bound/README.md) has a negative answer. The formal disproof (🟩 Full · Lean 4.37.1) covers the abstract auxiliary question. Tuza’s original conjecture remains open because it permits additional cover choices.

At book number at most five, every edge-minimal counterexample satisfies two lower bounds on the number of boundary edges in triangle families in a triple common neighborhood. The result allows arbitrary maximum degree. [Boundary theorem, six certificates and independent review](triple-neighborhoods/README.md)

**Formal verification of the graph-class theorems is ⬜ None.** Exact finite certificate checks and independent agent-assisted reviews are available.

- [Book-four degree-eleven theorem, proof and reproduction](book-four-eleven/README.md)
- [Independent incidence review](book-four-eleven/review-incidence/README.md)
- [Independent four-center certificate review](book-four-eleven/review-four-centers/README.md)
- [Independent-common-neighbor subtheorem](independent-codegree-four/README.md)
- [Pinned antecedent proofs and reviews](book-four-eleven/prerequisites.md)
- [Focused package verification record](verification.json)

[Tuza's primary statement](https://doi.org/10.1007/BF01787705) ·
[Tracking issue #343](https://github.com/ProgramComputer/open-math-research/issues/343)

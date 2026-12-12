# Common neighbors outside a matching of tight edges

**Partial theorem.** Let $G$ be an edge-minimal counterexample to Tuza’s conjecture with maximum degree at most eleven and at most five triangles per edge. Let $T$ consist of the edges in six four-cliques. For every subset $S$ of $T$, at least $|S|$ pairs $(e,z)$ have $e$ in $S$ and $z$ a common neighbor of its endpoints outside the vertices covered by $S$.

In particular, at least one vertex in nine lies outside the tight matching. Quantitatively,

$$
9|T|\le 4|V(G)|,\qquad 12|T|\le |E(G)|.
$$

One can route one path from each tight edge to an unmatched vertex, using each edge–common-neighbor incidence at most once and ending at most four paths per unmatched vertex. At least $\lceil |S|/2\rceil$ of the triangles leading outside $V(S)$ have all three edges in five triangles. The degree-eleven, book-five case of Tuza’s conjecture remains open. [Proof](proof.md) · [Manuscript](paper.tex) · [Independent review](review/README.md) · [Saturated triangle review](review/saturated.md) · [Tuza’s conjecture](https://doi.org/10.1007/BF01787705) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification.** ⬜ None. Two exact integer checkers reconstruct the finite inequality. [Verification record and commands](verification.md)

The subsequent theorem routes two paths from every tight edge and forces a pair of saturated unmatched pages at some tight edge. [Stronger cut and routing result](two-paths/README.md)

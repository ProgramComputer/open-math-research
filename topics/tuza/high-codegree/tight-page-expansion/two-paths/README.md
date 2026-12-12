# Two paths from each tight edge

**Partial theorem.** Suppose $G$ is an edge-minimal counterexample to Tuza’s conjecture with maximum degree at most eleven and at most five triangles per edge. Its edges in six four-cliques form a matching $T$. One can route two paths from each tight edge to vertices outside this matching, using each edge–common-neighbor incidence at most once. At most four paths end at each vertex. Hence

$$
5|T|\le 2|V(G)|,\qquad 13|T|\le |E(G)|.
$$

If $T$ is nonempty, some tight edge has **two distinct unmatched common neighbors**, and each forms a triangle with the edge in which all three sides belong to five triangles. More generally, in every subset $S$ of the matching at least $\lceil6|S|/5\rceil$ such triangles have their tight edge in $S$ and their third vertex outside $V(S)$. The proof uses fourteen local signatures. A subsequent exclusion leaves thirteen. [Saturated-page exclusion](../../tight-page-85/README.md) The degree-eleven, book-five case of Tuza’s conjecture remains open. [Proof](proof.md) · [Manuscript](paper.tex) · [Earlier one-path theorem and graph definitions](../README.md) · [Tuza’s statement](https://doi.org/10.1007/BF01787705) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification.** ⬜ None. Two exact checkers regenerated the endpoint and unmatched-vertex domains. [Verification record](verification.md) · [Independent review](review/README.md)

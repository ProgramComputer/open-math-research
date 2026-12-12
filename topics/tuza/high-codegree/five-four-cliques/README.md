# At most five four-cliques through an edge of a minimal Tuza counterexample

**Partial theorem.** Let $G$ be an edge-minimal counterexample to Tuza’s triangle packing–covering inequality, with maximum degree at most eleven and at most five triangles through each edge. Every edge of $G$ belongs to at most five copies of $K_4$. Equivalently, for each edge $xy$, its common neighbors span at most five edges. [Proof](proof.md) · [Manuscript](paper.tex) · [Original conjecture](https://doi.org/10.1007/BF01787705) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

The previous bound was six. Equality forced five common neighbors inducing $K_{2,3}$. This argument eliminates that entire equality case. Consequently, proving Tuza’s inequality in this degree and book range reduces to the subclass in which every edge belongs to at most five four-cliques. The inequality for the whole class remains open. [Preceding common-neighborhood theorem](../missing-path/README.md) · [First-stage verification](first-stage/README.md)

**Formal verification.** ⬜ None. Two independent agent-assisted reviews checked the finite enumeration and 9,431 explicit core certificates. [Reproduction and reviews](verification.md)

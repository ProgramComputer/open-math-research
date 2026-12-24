# Tuza’s inequality for graphs with a pseudoforest triangle cover

**Reviewed partial theorem.** Let $G$ be a finite simple graph. Suppose some set of edges meets all triangles and each connected component of that set has at most one cycle. Then the minimum size of a triangle edge cover is at most twice the maximum size of a packing of edge-disjoint triangles. The given cover need not be minimum. There is no bound on the number of cycles, vertex degrees or triangle multiplicities.

[Article, Theorem 1 and Sections 2–5](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Manuscript review](manuscript-review.md) · [Bicircular matroid interpretation and literature](matroids.md) · [Independent blind review](blind-review.md) · [Verification record](verification.md) · [Tuza’s original question](https://link.springer.com/article/10.1007/BF01787705#Abs1) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Formal verification is ⬜ None.** This is a mathematical proof with an independent agent-assisted review.

The [earlier reduction to disjoint cycles](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-22/notes/coordinator_pseudoforest_cover_two_factor_reduction_v1.md) left interactions among an arbitrary number of cycles unresolved. We restrict the blue neighborhoods along those cycles, show how to choose private triangles on every interacting cycle, and retain at least half without conflicts. The [earlier rank-two result](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-22/notes/challenger_two_cycle_cover_tuza_v2.md) allows cycle rank two in one component. Our result allows any number of unicyclic components.

The general conjecture remains open. The complete graph on seven vertices has no such cover.


## Reproduce the article

Use Python 3.10 or later, Git and [Tectonic 0.17.0](../../../shared/manuscripts/README.md). The first compilation needs access to the TeX bundle. From the repository root run

```sh
python3 shared/manuscripts/check.py --build topics/tuza/pseudoforest/paper.tex
```

Expect a line beginning with `PASS`. This checks the inputs, linked records and exact PDF bytes. The proof uses no computational assumption.

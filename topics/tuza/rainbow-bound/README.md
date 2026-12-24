# Vertex covers can exceed twice the rainbow matching number

**Disproof of [question R](https://github.com/pappa211/ai-math-experiments/blob/e93e3c8b5a04b561190d02dd4c6092bc0903b1bf/papers/tuza-further-investigations/main.md#L520-L528)** in AI Math Experiments, *Further Investigations of Tuza’s Conjecture*, 1 November 2026, Section 6, p. 18. In a properly edge-colored triangle-free graph, suppose nonnegative edge weights sum to one at every vertex and to at most one for every color. R asks whether some vertex cover has size at most twice the largest number of disjoint edges with distinct colors.

**Formal verification is 🟩 Full · Lean 4.37.1** for the negative answer to R. [Formal statement](lean/RainbowQuestion.lean) · [Checked disproof](lean/CoverBound.lean) · [Verification record](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25593160.svg)](https://doi.org/10.5281/zenodo.25593160)

[Article, Theorem 1](paper.pdf#page=2) · [PDF](paper.pdf) · [LaTeX](paper.tex) · [Blind review](blind-review.md) · [Sources and search limits](sources.md) · [Issue #630](https://github.com/ProgramComputer/open-math-research/issues/630)

Four alternating squares and one separate edge give an 18-vertex example. The joining edges all use one color. They pair opposite vertices in one square with adjacent vertices in the other. This forces at least five cover vertices for each joined pair. In all, the minimum cover has size 11, and the maximum rainbow matching has size 5.

The formal theorem proves the sufficient bounds $11\le\mathrm{vc}(J)$ and $\rho(J,c)\le5$ for the witness and refutes the universal statement. The matching and cover attaining equality and the extension to strictly positive weights are proved in the article. The example does not have the full graph-triangle representation. [Tuza’s original conjecture](../README.md) remains open.

## Reproduce

Use Python 3.10 or later with assertions enabled, Git, Bash, the [pinned Lean release](https://github.com/leanprover/lean4/releases/tag/v4.37.1) and [Tectonic 0.17.0](../../../shared/manuscripts/README.md). Run these commands from the repository root. The verification script downloads mathlib and its dependencies. Choose a new directory for its output.

1. Run `python3 -B topics/tuza/rainbow-bound/example.py`. Expect 18 vertices, 25 edges, a cover of size 11 and a rainbow matching of size 5.
2. Run `bash topics/tuza/rainbow-bound/lean/verify.sh /tmp/rainbow-check`. Expect a final `PASS` for Lean, Nanoda and Lean4Lean.
3. Run `python3 shared/manuscripts/check.py --build topics/tuza/rainbow-bound/paper.tex`. Expect a `PASS` for the clean PDF and reviewed inputs.

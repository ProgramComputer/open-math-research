# Tuza’s conjecture for six-degenerate graphs

**Reviewed partial theorem.** Suppose every nonempty subgraph of a finite simple graph $G$ has a vertex of degree at most six. If $\nu(G)$ is the largest number of pairwise edge-disjoint triangles and $\tau(G)$ is the fewest edges meeting every triangle, then

$$
\tau(G)\le 2\nu(G).
$$

[Tuza’s original question](https://link.springer.com/article/10.1007/BF01787705#Abs1) asks for this inequality for every finite simple graph. The general case remains open. Six-degeneracy allows unbounded maximum degree and unbounded numbers of triangles through an edge.

**Formal verification — ⬜ None.** The proof is on paper. There is no Lean or Rocq verification.

[Theorem 1 and Corollary 2, p. 1](paper.pdf#page=1) · [Proof, §§2–5](paper.pdf#page=2) · [LaTeX source](paper.tex) · [Independent review](review.md) · [Verification and sources](verification.md) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

## Why deleting degree-five vertices works

Suppose $G$ has no isolated vertices, violates the inequality, and every subgraph with fewer edges satisfies it. Theorem 1 excludes vertices of degree six. It also shows that deleting all degree-five vertices leaves a nonempty induced subgraph of minimum degree at least seven. This contradicts six-degeneracy in a smallest counterexample in the class.

The proof follows [the deletion argument for five-degeneracy](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md#L2227-L2260) and uses [the single-vertex cover argument shared by Ruilin Shi](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L505-L545). We choose a cover outside a vertex and its degree-five neighbors first. In the triangle-free graph that remains outside, each such neighbor forbids at most one pair in an independent set. [Lemma 5 and the final count, pp. 5–6](paper.pdf#page=5) show how to avoid all these pairs at once.

## Rebuild

Use Python 3.10 or later and Tectonic 0.17.0 with its default bundle. The first build needs internet access. From the repository root, run

~~~sh
python3 shared/manuscripts/check.py --build topics/tuza/six-degenerate/paper.tex
~~~

Expect a byte-identical six-page PDF and a PASS line. The [verification record](verification.md#reproduce-the-checks) also gives the citation check.

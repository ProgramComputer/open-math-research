# A degree-seven deletion test for Tuza’s conjecture

**Partial theorem.** Let $X$ be a finite simple graph. Tag each vertex whose degree in $X$ is at least nine. Keep these tags fixed. Repeatedly apply any of the following rules, using current degrees and current neighbors.

1. Delete a vertex of degree at most six.
2. Delete all three vertices of a path of length two whose vertices each have degree seven. The ends may be adjacent.
3. Delete a vertex of degree seven with fewer than six tagged neighbors.

If some sequence empties $X$, then $\tau(X)\le 2\nu(X)$, where $\nu$ is the largest number of edge-disjoint triangles and $\tau$ is the fewest edges meeting all triangles. [Zsolt Tuza’s original question](https://link.springer.com/article/10.1007/BF01787705#Abs1) asks for this inequality for every graph. The test covers all [six-degenerate graphs](../six-degenerate/README.md) and some graphs of degeneracy seven with unbounded maximum degree. The case of all seven-degenerate graphs remains open.

**Formal verification — ⬜ None.** The proof uses finite computations. There is no Lean or Rocq verification.

[Theorem 1](paper.pdf#page=1) · [Corollary 2 and proof of the deletion test](paper.pdf#page=2) · [Proof of Theorem 1, §§2–6](paper.pdf#page=3) · [LaTeX source](paper.tex) · [Verification](verification.md) · [Mathematical review](review.md) · [Manuscript review](manuscript-review.md) · [Sources](sources.md) · [Issue 343](https://github.com/ProgramComputer/open-math-research/issues/343)

## Why the original degrees matter

Suppose $G$ has no isolated vertices, violates the inequality and every subgraph with fewer edges satisfies it. Delete its degree-five vertices to obtain $H$. The six-degeneracy theorem gives a nonempty $H$ of minimum degree at least seven. [Section 3](paper.pdf#page=4) shows that the degree-seven vertices in $H$ are exactly those of $G$. In $G$ they induce a graph of maximum degree at most one, and each has at least six neighbors of degree at least nine. Those neighbors can lose edges during the deletion process. Their tags still record the needed lower bound in the input.

[Proposition 8](paper.pdf#page=11) explains why using just two centers and allowing arbitrary triangle-free remainders cannot always exclude an adjacent pair of degrees seven and eight. This is a limitation of the method. It gives no counterexample to the conjecture.

## Reproduce the result

Use Python 3.10 or later with its standard library. For the PDF use Tectonic 0.17.0 with its default bundle. The first build needs internet access. From the repository root run

```sh
python3 -B topics/tuza/seven-core/verify.py
python3 -B topics/tuza/seven-core/mixed.py
python3 -B topics/tuza/seven-core/obstruction.py
python3 shared/manuscripts/check.py --build topics/tuza/seven-core/paper.tex
```

Expect each computation to end with `PASS` and the build to match the 13-page PDF byte for byte. The [verification record](verification.md#reproduce-the-checks) gives expected counts and commands for the independent C++17 check.

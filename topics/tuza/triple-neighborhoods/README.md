# Triangle boundaries in the common neighborhoods of three vertices

**Partial theorem for Tuza’s problem.** In an edge-minimal counterexample with at most five triangles through each edge, take the common neighborhood of any three vertices. Choose $t$ triangles in it, omitting at least one face from every tetrahedron. If $b$ edges belong to exactly one chosen triangle and $v$ vertices are used, then

$$
11b\geq 6t,\qquad 3b\geq2v.
$$

The theorem allows arbitrary maximum degree. If either inequality fails in any graph of book number at most five, one of six explicit packing and cover certificates gives a reduction in the original graph. In an edge-minimal counterexample, the clique complex of every graph subgraph of the triple’s common neighborhood collapses to a graph. Tuza’s inequality for all graphs of book number at most five remains open. [Proof and consequences](proof.md) · [Manuscript](paper.tex) · [Literature](sources.md) · [Tuza’s conjecture](https://doi.org/10.1007/BF01787705)

**Formal verification.** ⬜ None. The proof uses exact finite graph certificates and a counting argument. [Verification and independent review](verification.md)

## Reproduction

The square and path certificates use the Python standard library. From this directory run

```sh
python3 -B three-rim-pages/verify.py
python3 -B five-vertex-path/verify.py
```

The path replay also checks the obstruction for markings confined to saturated edges. [Independent replay](review/README.md) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

[Theorem 1 and reductions, pp. 2–3](paper.pdf#page=2) · [Counting argument and collapse, pp. 4–5](paper.pdf#page=4) · [Certificate replay, §5](paper.pdf#page=5)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/tuza/triple-neighborhoods/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

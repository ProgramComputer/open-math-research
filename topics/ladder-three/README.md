# Three-edge packings on two-row ladders

On a two-row ladder of length $n$, give weight $t$ to each connected piece with one, two or three edges. Count unordered collections of vertex-disjoint pieces, allowing unused vertices and distinguishing different edge sets.

**Theorem.** For every $n\ge1$ the resulting polynomial has $n$ simple negative zeros, exactly one in each gap between consecutive zeros at length $n+1$.

[Alexandersson’s question, “Two-row ladders”, cap three](https://github.com/PerAlexandersson/RealRooted/issues/2646) · [Research and screening](https://github.com/ProgramComputer/open-math-research/issues/448)

**🟩 Full · Lean 4.36.0** [Checked theorem](lean/LadderSolution.lean) · [Separate statement](lean/LadderStatement.lean) · [Verification and build instructions](verification.md)

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.24861564](https://zenodo.org/badge/DOI/10.5281/zenodo.24861564.svg)](https://doi.org/10.5281/zenodo.24861564)

[Proof](proof.md) · [Manuscript](paper.tex) · [Blind review](blind-review.md) · [Final board review](board-review.md) · [Exact checks](checks/) · [Provenance](provenance.md)

The proof uses a second-order difference of adjacent determinants. The global vertex-capacity test in [the board definition](lean/BoardSpec.lean) excludes both overlaps and pieces crossing the right boundary. [The equivalence proof](lean/Board.lean) connects it to the counting algorithm.

## Other caps

The proposed cutoff $1\le s\le6$ fails at cap six. [Exact counterexamples and the remaining classification question](classification/README.md) are separate from the Lean theorem above.

The [complete finite-cap classification](../ladder-caps/README.md) puts this result in context. For fixed positive integer caps, the all-width property holds exactly for caps one through five.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ladder-three/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

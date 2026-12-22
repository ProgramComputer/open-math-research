# Two-edge packings on two-row ladders

A piece is a single edge or two edges sharing a vertex. On a two-row ladder with $n$ columns, count each unordered collection of vertex-disjoint pieces once, with weight $t$ per piece. Unused vertices are allowed.

**Theorem.** The resulting polynomial has $n$ simple negative zeros. For every $n\ge1$ exactly one lies in each gap between consecutive zeros of the next polynomial.

[Per Alexandersson’s original question, “Two-row ladders”, November 24, 2026](https://github.com/PerAlexandersson/RealRooted/issues/2646) · [Source and scope](provenance.md) · [Research record](https://github.com/ProgramComputer/open-math-research/issues/443)

This answers the unweighted cap-two conjecture. The [cap-three proof](../ladder-three/README.md) answers the separate conjecture. The [finite-cap classification](../ladder-caps/README.md) locates both within the full range.

**🟩 Full · Lean 4.36.0** [Lean 4.36.0 theorem](lean/LadderSolution.lean) · [Independent statement](lean/LadderStatement.lean) · [Build and audit](verification.md)

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.24834377](https://zenodo.org/badge/DOI/10.5281/zenodo.24834377.svg)](https://doi.org/10.5281/zenodo.24834377)

[Proof](proof.md) · [Manuscript](paper.tex) · [Blind review](blind-review.md) · [Formal scope review](formal-review.md) · [Independent transfer check](checks/review-check.py) · [Exact signs](checks/certificate.py)

The proof uses a recurrence advancing by two columns. The adjacent determinant changes sign far from the zeros. Bounding the zeros first lets the recurrence certify positivity on just the required interval.

The [complete finite-cap classification](../ladder-caps/README.md) puts this result in context. For fixed positive integer caps, the all-width property holds exactly for caps one through five.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ladder-two/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

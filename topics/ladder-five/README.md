# Strict interlacing for five-edge packings on two-row ladders

Let $P_n(t)$ count unordered vertex-disjoint packings on the ordinary two-row ladder with $n$ columns. Each piece is a connected set of one through five edges and contributes a factor $t$. Distinct edge sets count separately. Vertices may remain unused.

**Theorem.** For every $n\ge1$, $P_n$ has $n$ simple negative roots. Each gap between successive roots of $P_{n+1}$ contains exactly one root of $P_n$.

**🟩 Full · Lean 4.36.0** for cap five at every length.

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.25062069](https://zenodo.org/badge/DOI/10.5281/zenodo.25062069.svg)](https://doi.org/10.5281/zenodo.25062069)

[Argument](proof.md) · [Manuscript](paper.tex) · [Blind review](review.md) · [Exact checker](verify.py) · [Formal statement](lean/FiveStatement.lean) · [Lean development](lean/FiveSolution.lean) · [Verification](verification.md)

ProgramComputer proposed the [fixed-cap classification](https://github.com/ProgramComputer/open-math-research/issues/450) and developed this argument with AI assistance. [Per Alexandersson’s two-row ladder questions](https://github.com/PerAlexandersson/RealRooted/issues/2646) concern [cap two](../ladder-two/README.md) and [cap three](../ladder-three/README.md). The five-edge case sits between [cap four](../ladder-four/README.md), which works at every length, and [cap six](../ladder-six/README.md), which fails at length 89.

The proof uses a 26-state transfer and a recurrence for the determinants of adjacent rows. On the middle two intervals, comparing a determinant with the one four columns earlier suffices. The [full classification](../ladder-caps/README.md) gives a nonreal zero for every larger finite cap at some width.

The [complete finite-cap classification](../ladder-caps/README.md) puts this result in context. For fixed positive integer caps, the all-width property holds exactly for caps one through five.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ladder-five/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

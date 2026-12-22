# Strict interlacing for four-edge packings on two-row ladders

Let $P_n(t)$ count unordered vertex-disjoint packings on the ordinary two-row ladder with $n$ columns. Each piece is a connected set of one to four edges and contributes a factor $t$. Different edge sets count separately. Vertices may remain unused.

**Theorem.** For every $n\ge1$, $P_n$ has $n$ simple negative roots. Each gap between successive roots of $P_{n+1}$ contains exactly one root of $P_n$.

**🟩 Full · Lean 4.36.0** for cap four at every length.

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.25040344](https://zenodo.org/badge/DOI/10.5281/zenodo.25040344.svg)](https://doi.org/10.5281/zenodo.25040344)

[Proof](proof.md) · [Manuscript](paper.tex) · [Formal statement](lean/FourStatement.lean) · [Lean proof](lean/FourSolution.lean) · [Verification and reproduction](verification.md) · [Blind review](review.md)

ProgramComputer posed the [fixed-cap classification question](https://github.com/ProgramComputer/open-math-research/issues/450) and developed this proof with AI assistance. [Per Alexandersson’s original “Two-row ladders” questions](https://github.com/PerAlexandersson/RealRooted/issues/2646) concern caps [two](../ladder-two/README.md) and [three](../ladder-three/README.md). Cap four allows an entire square as one piece for the first time. The proof derives a 15-term recurrence and uses four intervals to control the signs of its adjacent determinants.

The [cap-six disproof](../ladder-six/README.md) and the [unrestricted theorem](../covered-ladder/README.md) show that varying the cap can change the answer in both directions. The [classification](../ladder-three/classification/README.md) remains open for larger caps. The [cap-five proof](../ladder-five/README.md) extends the positive result by one edge.

The [four-interval checker](four_intervals.py) accompanies the proof. The [earlier 32-interval calculation](verify.py) is retained for comparison.

The [complete finite-cap classification](../ladder-caps/README.md) puts this result in context. For fixed positive integer caps, the all-width property holds exactly for caps one through five.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ladder-four/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

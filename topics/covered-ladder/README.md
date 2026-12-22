# Strict interlacing for covered components on ladders

Let $L_n=P_2\square P_n$ be the ordinary two-row ladder. Select any subset of its edges and give each connected component containing an edge weight $t$. Isolated vertices have weight one. The sum is $P_n(t)=C(L_n;1,1,t)$, equivalently the polynomial of unordered vertex-disjoint packings of connected edge sets with no size cap.

**Theorem.** For every $n\ge1$, $P_n$ has $n$ simple negative roots. Each open gap between consecutive roots of $P_{n+1}$ contains exactly one root of $P_n$.

**🟩 Full · Lean 4.36.0** for the unrestricted packing theorem.

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.24899943](https://zenodo.org/badge/DOI/10.5281/zenodo.24899943.svg)](https://doi.org/10.5281/zenodo.24899943)

[Proof](proof.md) · [Manuscript](paper.tex) · [Formal statement](lean/FreeStatement.lean) · [Lean endpoint](lean/FreeSolution.lean) · [Verification](verification.md) · [Blind review](review.md)

The graph invariant is Martin Trinks’s [covered components polynomial](https://doi.org/10.37236/2072), [Definition 3, equation (4), page 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i1p50/pdf/#page=3), published February 29, 2012. ProgramComputer posed the unrestricted question in [issue #450](https://github.com/ProgramComputer/open-math-research/issues/450) and developed the proof with AI assistance. The question extends the model in [Per Alexandersson’s “Two-row ladders”](https://github.com/PerAlexandersson/RealRooted/issues/2646), which asks about caps [two](../ladder-two/README.md) and [three](../ladder-three/README.md).

The [cap-six counterexample](../ladder-six/README.md) shows why the unrestricted result matters. Limiting component size can destroy the root property. Every fixed ladder eventually allows every subset as the cap increases, so no single ladder or adjacent pair can refute all sufficiently large caps. The [finite-cap classification](../ladder-caps/README.md) gives the exact cutoff at five.

The [complete finite-cap classification](../ladder-caps/README.md) puts this result in context. For fixed positive integer caps, the all-width property holds exactly for caps one through five.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/covered-ladder/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

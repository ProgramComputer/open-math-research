# The proposed ladder cutoff fails at six

For a fixed positive integer $s$, let $P_{s,n}(t)$ count unordered vertex-disjoint packings of connected edge sets of size one through $s$ on the ordinary two-row ladder with $n$ columns. Each piece has weight $t$. Let $H(s)$ mean that for every $n\ge1$ there are $n$ simple negative roots, one in each gap between successive roots at length $n+1$.

[The proposed classification](https://github.com/ProgramComputer/open-math-research/issues/450) was $H(s)\iff 1\le s\le6$. **This equivalence is false.** At $s=6$ and $n=89$ the polynomial has a nonreal root. With $P=P_{6,89}$ the exact certificate is

$$
\bigl((P')^2-PP''\bigr)(-33/5)<0.
$$

**🟩 Full · Lean 4.36.0** for the disproof of this equivalence.

Archived Lean proof sources · [![Zenodo DOI 10.5281/zenodo.24889257](https://zenodo.org/badge/DOI/10.5281/zenodo.24889257.svg)](https://doi.org/10.5281/zenodo.24889257)

[Proof](proof.md) · [Manuscript](paper.tex) · [Formal statement](lean/SixStatement.lean) · [Lean theorem](lean/SixSolution.lean) · [Verification and reproduction](verification.md) · [Blind review](review.md)

The [graph definition](lean/SixGraph.lean) uses actual edges. The [transfer theorem](lean/SixTransfer.lean) derives the recurrence from the sum over packings for all caps and lengths. The [integer certificate](lean/SixCalcRows.lean) computes only the value and first two derivatives needed for the sign.

## Scope and attribution

ProgramComputer proposed this extension on December 5, 2026 and developed the disproof with AI assistance. Per Alexandersson’s [“Two-row ladders” questions](https://github.com/PerAlexandersson/RealRooted/issues/2646) concern [cap two](../ladder-two/README.md) and [cap three](../ladder-three/README.md). Both positive theorems stand.

The [full classification](../ladder-caps/README.md) gives five as the largest cap with all-width strict interlacing. The [broader computational investigation](../ladder-three/classification/README.md) records additional obstructions, including the earlier pair 84 and 85, and finite evidence for caps four and five. Those computations lie outside this Lean theorem. Separate all-length proofs cover [cap four](../ladder-four/README.md) and [cap five](../ladder-five/README.md).

The [complete finite-cap classification](../ladder-caps/README.md) puts this result in context. For fixed positive integer caps, the all-width property holds exactly for caps one through five.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/ladder-six/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

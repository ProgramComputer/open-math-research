# When do balanced arrays with two blocks have real zeros?

A labeled binary array has $n$ rows, $d$ special columns and $L\ge1$ ordinary columns. Each row may use **either** at most $r$ special columns **or** any subset of ordinary columns, with $1\le r\le d$. All cells have unit weight. Count each array once. Let $a_k$ count arrays with $k$ ones in every column and put $P(z)=\sum_k a_k z^k$.

**Divisibility criterion.** At every fixed height $n$, all sufficiently large widths $L$ give only real zeros **if and only if** $r\mid d$. More precisely,

$$
r\mid d\quad\Longleftrightarrow\quad
\forall n\ \exists W\ \forall L\ge W,\quad P\ \text{splits over }\mathbb R.
$$

- If $r\mid d$, eventually all $\lfloor nr/(d+r)\rfloor$ roots are distinct and negative. All internal ratios $a_k^2/(a_{k-1}a_{k+1})$ grow without bound.
- Otherwise, for any $H\ge1$, every sufficiently large height has $H$ internal indices spaced $r$ apart at which those ratios tend to zero as $L$ grows. Consequently $P$ eventually fails to split over the reals. The theorem gives no count of distinct nonreal pairs.

[Proof](proof.md) · [Manuscript](paper.tex) · [Exact example](example.md) · [Literature](literature.md) · [Independent review](review.md)

## Formal verification

**🟩 Full · Lean 4.37.0** for the two-block theorem, from the labeled arrays through the degree, the coefficient inequalities, the root witnesses and the splitting criterion.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25221209.svg)](https://doi.org/10.5281/zenodo.25221209)

[Array definitions](lean/BlockStatement.lean) · [Standalone specification](lean/BlockClaim.lean) · [Final theorem](lean/BlockSolution.lean) · [Build, axiom audit and kernel replay](verification.md)

## Why divisibility matters

The special columns occupy at least $\lceil dk/r\rceil$ rows. When $r\mid d$, the number of rows left for ordinary columns falls by a constant amount at each quota step. Otherwise the drop changes periodically. Those changes can make the two neighboring coefficients grow faster in product than the central coefficient squared.

This classifies a hereditary extension of [Alexandersson’s balanced-array problem](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). His model has a single cap and allows all supports of permitted size. The nondivisible examples here prohibit mixing the blocks. The [uniform-cap conjecture](../README.md) remains open. [Issue #2](https://github.com/ProgramComputer/open-math-research/issues/2)

ProgramComputer developed this result with assistance from OpenAI Codex. A separate agent performed the blind review.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/balanced-arrays/block-dichotomy/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

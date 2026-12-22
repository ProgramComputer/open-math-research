# Coefficient order for geometric sums in products of linear forms

Expand a product of homogeneous linear forms with nonnegative coefficients. Give each variable a state. Replace its entire power $x_j^m$ by $1$ in the low state, $1+z+\cdots+z^m$ in the free state, or $z^m$ in the high state. Multiply across variables and sum the weighted monomials. Let $a$ be the resulting coefficient row, extended by zero.

**Theorem.** The row is log-concave with no internal zeros. Raise any number of states in the order low, free, high, and multiply the original product by any finite collection of additional nonnegative linear forms before transforming. The new row $b$ satisfies

$$
a_r b_s\ge a_s b_r\qquad(r\lt s).
$$

When the states are unchanged and exactly one factor is inserted, $b$ also precedes the right shift of $a$ in this order.

For example, take $F=(x+y)(x+2y)$ with $y$ free. As $x$ goes from low to free to high the rows are $(6,5,2)$, $(6,9,6)$ and $(2,5,6)$. The repeated occurrence $x^2$ contributes $1+z+z^2$ in the middle case.

[Proof](proof.md) · [Manuscript](paper.tex) · [Exact computations](verification.md#finite-checks) · [Literature and scope](literature.md)

## Formal verification

**🟩 Full · Lean 4.37.0** for the coefficient theorem, including simultaneous state changes, arbitrary additional factors, the one-factor upper bound and absence of internal zeros.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25219386.svg)](https://doi.org/10.5281/zenodo.25219386)

[Standalone statement](lean/TransferStatement.lean) · [Final theorem](lean/TransferSolution.lean) · [Build and kernel checks](verification.md) · [Blind review](blind-review.md)

## Application

The theorem supplies the coefficient inequalities in a [proof of strict interlacing for commuting swaps below the longest permutation](../README.md). This application has partial Lean coverage. The passage from permutations to products of linear forms and from ordered coefficients to real roots is proved on paper. [Alexandersson’s general left-cover question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture) remains open.

ProgramComputer developed this work with assistance from OpenAI Codex. A separate agent performed the blind review.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

[Theorem 1 and proof, pp. 2–4](paper.pdf#page=2) · [Application and proof, pp. 4–8](paper.pdf#page=4) · [Verification scope, §4](paper.pdf#page=8)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/lascoux/linear-transfer/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

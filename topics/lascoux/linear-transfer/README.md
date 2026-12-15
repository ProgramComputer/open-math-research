# Coefficient inequalities for products of linear forms

Expand any product of homogeneous linear forms with nonnegative coefficients. Independently label each variable low, free or high. For each variable replace its entire power $x_j^m$ by $1$, $1+z+\cdots+z^m$ or $z^m$, respectively. In each monomial multiply the resulting factors and retain its coefficient. Let $a$ be the final coefficient row.

**Proposed theorem.** The row is log-concave with no internal zeros. Increase any number of labels in the order low, free, high, and multiply the original product by any additional nonnegative linear forms before transforming. The new row $b$ satisfies

$$
a_r b_s\ge a_s b_r\qquad(r\lt s).
$$

With labels unchanged and just one additional factor, the new row also precedes the shift of the old row in the same order.

[Proof](proof.md) · [Standalone specification](lean/TransferStatement.lean) · [Lean endpoint](lean/TransferSolution.lean) · [Build script](lean/verify.sh)

**Review pending.** The coefficient theorem is the scope of the Lean proof. The [proposed written application](application.md) gives strict interlacing for an unbounded family of left weak covers in [Alexandersson’s staircase question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture). The full question remains open. [Issue #440](https://github.com/ProgramComputer/open-math-research/issues/440)

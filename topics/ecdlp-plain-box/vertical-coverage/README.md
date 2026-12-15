# Distinct chord sums with one coefficient fixed

Fix a prime $p>3$, a coefficient $A\in\mathbb F_p$ and any set $S$ of $m$ abscissas with $24\le m\le\sqrt p$. On $y^2=x^3+Ax+b$ let $R_b$ be the set of distinct affine targets obtained by adding two points with distinct abscissas in $S$. Use the [explicit chord formulas](proof.md) also at singular parameters.

**Proposed exceptional-set theorem.** For every integer $T\ge0$,

$$
m^2\,\bigl|\{b\in\mathbb F_p:|R_b|\le T\}\bigr|\le (12m+5120T)p.
$$

At $m=\lfloor\sqrt p\rfloor$ this gives a positive proportion of targets outside an exceptional set. Its size depends on the desired proportion. The argument counts actual sums and allows an arbitrary fixed set, including a short interval.

**Formal verification in progress.** [Independent statement](lean/VerticalStatement.lean) · [Lean proof](lean/VerticalSolution.lean) · [Rebuild](lean/verify.sh)

[Written proof](proof.md) · [Tracking issue #467](https://github.com/ProgramComputer/open-math-research/issues/467) · [Kaarelson v2, §11, problem 1, p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56)

This is partial progress on the prescribed-model question. The theorem allows exceptional curves and concerns order two. The original question asks for every prescribed nonsingular model at each fixed order.

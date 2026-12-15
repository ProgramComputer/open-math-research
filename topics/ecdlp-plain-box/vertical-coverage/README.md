# Distinct chord sums with one coefficient fixed

Fix a prime $p\gt 3$, a coefficient $A\in\mathbb F_p$ and any set $S$ of $m$ abscissas with $24\le m\le\sqrt p$. On $y^2=x^3+Ax+b$ let $R_b$ be the set of distinct affine targets obtained by adding two points with different abscissas in $S$. Use the [explicit chord formulas](proof.md) also at singular parameters.

**Exceptional-set theorem.** For every integer $T\ge0$,

$$
m^2 \bigl|\lbrace b\in\mathbb F_p:|R_b|\le T\rbrace\bigr|
\le (12m+5120T)p.
$$

Thus the fraction of all shifts giving at most $m^2/(5120\kappa)$ targets is at most $12/m+1/\kappa$ for every $\kappa\gt 1$. At $m=\lfloor\sqrt p\rfloor$ this gives a positive proportion of the group for nonsingular members outside that exceptional set. A collision between two different eligible unordered pairs can occur at most three times as $b$ varies. [Three shifts really can occur](examples.md).

[Proof](proof.md) · [Manuscript](paper.tex) · [Exact examples and reproduction](examples.md) · [Literature and scope](literature.md)

## Formal verification

**🟩 Full · Lean 4.37.0** for the displayed integer inequality, starting from the affine coordinate equations.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25218309.svg)](https://doi.org/10.5281/zenodo.25218309)

[Independent statement](lean/VerticalStatement.lean) · [Lean proof](lean/VerticalSolution.lean) · [Build, axiom audit and both kernel replays](verification.md) · [Blind review](blind-review.md)

## What remains open

[Kaarelson v2, §11, problem 1, printed p. 56](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56) asks for every prescribed nonsingular model at each fixed order. This theorem concerns order two and permits exceptional models. The earlier [cubic-family theorem](../cubic-moments/README.md) counted available inputs. Here the quantity bounded is the number of distinct targets. [Tracking issue #467](https://github.com/ProgramComputer/open-math-research/issues/467)

ProgramComputer developed this result with OpenAI Codex assistance. A separate agent performed the blind review.

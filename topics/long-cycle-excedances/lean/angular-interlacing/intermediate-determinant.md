# Original intermediate root lists from an unpointed determinant

At lower size $251\le n\lt10000$, cutoff $k\ge8$ and $2k\le n\le20k$, suppose
the normalized original-row determinant is strictly positive whenever
$\sin\theta\gt0$, $\cos\theta\ge0$ and $n\sin^2\theta\ge6/5$. Then the
original minimum-cycle excedance enumerators at sizes $n$ and $n+1$ and
the same cutoff $k$ have strictly interlacing negative roots after
removal of the common zero, with old quotient degree $n-2$. The
undivided rows weakly interlace.
[Conditional Lean statement](OriginalIntermediateDeterminant.lean)

The determinant uses the normalization $F_m=R^m E_{m,k}(t)/(m!(1-t)^m)$
for $R=\pi/\sin\theta$ and $t=-\exp(-R\cos\theta)$. In particular, each
size appears with its own factorial. The argument substitutes this
normalization in the integer-phase determinant. The first middle sample
satisfies the same sine load as the determinant hypothesis.
[Normalization](RepositoryBoundedInterlacing.lean) ·
[Middle witnesses](IntermediateAngularMiddle.lean)

The finite exterior theorem supplies the signed original roots for
$251\le n\lt1000$. The bounded-aspect exterior theorem supplies them for
$1000\le n\lt10000$. In both ranges their moduli are strictly before the
first middle sample. The existing seam theorem joins the lists and
uses reciprocity to recover the complete root lists.
[Lower sizes](../../small-row-windows/OriginalFiniteExterior.lean) ·
[Higher sizes](../all-aspect-exterior/IntermediateOrderedExterior.lean) ·
[Original seam theorem](../all-sizes-high-cutoff/IntermediateLiteralInterlacing.lean)

## Verification

The [hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46983096269)
compiled 366 repository modules at source
`af690878da37d22677ed34e0a8ac59416f1cdf70`. It used Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` and supplying sources at
`46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. Lean's bundled checker
replayed `OriginalIntermediateDeterminant`. Its endpoint
`RepositoryQuotientAudit.original_bounded_intermediate_interlacing_of_determinant`
uses only `propext`, `Classical.choice` and `Quot.sound`.

An independent agent-assisted scope review checked the size split at
999 and 1000, including the upper endpoint 9999. Both exterior sources
place their ordered original old roots below the same integer seam and
supply the signs of the original successor at fixed cutoff. The review
also checked the row-specific factorial normalization and the degree,
common zero and interlacing conventions in the conclusion.

The [archived log](https://github.com/ProgramComputer/open-math-research/actions/runs/46983096269/artifacts/15663712574)
has SHA-256 `52c45d9c1277c2d8c63a82400ab12abe3cabac8583bb0cb65e7bb3b88ddca019`.
The artifact archive digest is
`d60eb4b0c8a340bab93aa50d9d6cc3e1b08db99a0f4e2025c5544e2f713bdb4b`.

~~~sh
driver=topics/long-cycle-excedances/lean/angular-interlacing/check-intermediate-determinant.py
python3 -B "$driver" --plan
python3 -Bu "$driver" /tmp/lean-intermediate-determinant
~~~

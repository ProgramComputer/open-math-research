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

The pinned build and replay for this composition are pending.

~~~sh
driver=topics/long-cycle-excedances/lean/angular-interlacing/check-intermediate-determinant.py
python3 -B "$driver" --plan
python3 -Bu "$driver" /tmp/lean-intermediate-determinant
~~~

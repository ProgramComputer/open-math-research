# Original centered rows from the wider intermediate contour

The contour adapter uses the original permutation numerator, its adjacent
normalized Fourier integrals, and the enclosed odd poles. For
$1000\le n<10000$, $k\ge8$, and $20k\le n$, it gives the centered old-row and
signed successor estimates from the two quantitative boundary bounds
on a common circle.

Write $p=s+\pi i$, $r=|p|$, $S=\pi/r$, and $C=s/r$. Whenever $s\ge0$
and $nS^2\ge1$, the boundary hypothesis supplies a pole-regular
circle of radius $R$ with $r<R\le(1+3/k)r$. Let $T$ be the original
generating numerator and $F_m$ the normalized integral of its original
Fourier trace on that circle. Set $W=r(r/R)^n/(2|T(p)|)$. The two
boundary inequalities are

$$
W|F_n|<\frac1{25},
\qquad
W\left|\frac rR F_{n+1}-C F_n\right|<\frac S{25}.
$$

The [regular-contour transfer](../../../lean/fourier-centered/RepositoryFourierPairedRows.lean)
pairs the principal poles and uses the two checked widened minor sums.
The [conditional interlacing theorem](RepositoryIntermediateWideCenteredRows.lean)
then joins the centered roots with the original signed exterior witnesses.
The boundary bounds are its remaining premise. A pointwise bound on the
[scaled original trace](OriginalWideScaledTraceBoundary.lean) gives both
inequalities on the same circle. [Verification record](verification-trace.md)

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/centered/check.py --plan
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/centered/check.py /tmp/lean-intermediate-original-centered
```

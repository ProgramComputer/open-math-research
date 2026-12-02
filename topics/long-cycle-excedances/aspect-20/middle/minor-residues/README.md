# Intermediate minor residues on the wider circle

Take $1000\le n<10000$, $k\ge8$ and $20k\le n$. Let $r^2=s^2+\pi^2$ with $s\ge0$, and suppose $n(\pi/r)^2\ge1$. The circle may have radius up to $(1+3/k)r$. For positive nonprincipal pole index $j\ge1$, use $w_j=s+(2j+1)\pi i$. Define $T$ as the original generating numerator at argument $-\exp(-s)$.

An enclosed pole satisfies the pointwise bound

$$
\left(\frac r{|w_j|}\right)^n
\left|\frac{T(w_j)}{T(w_0)}\right|\le \exp(-3j).
$$

The [literal-sum theorem](RepositoryIntermediateWideMinorSums.lean) uses this estimate for the normalized old-row sum and the signed successor contrast. Their absolute values are at most $1/12$ and $(\pi/r)/4$, respectively.

## Exact certificate

Enclosure restricts the height to $5\le s\le315$ and the pole label to $2j+1<95$. For each adaptive rectangle in $k$ and $s$, use a lower bound on the radial logarithm from $\log(1+u)\ge u/(1+u)$ and a lower bound on $n$ from the box, aspect and angle. The upper bound on the log-numerator chord uses the smaller of the actual pole-height and circle-radius estimates. Round the half-integral power up to an integer. The gamma mesh uses the Stirling peak plus the inverse mesh width, or a geometric tail bounded using the degree-ten Taylor sum.

The exact rational comparisons certify 1,487 pole inequalities on 302 rectangles. The remaining 21 rectangles have empty pole support. The worst upper bound on the logarithmic ratio divided by $j$ is at most $-3.006704$. The [split tree](IntermediateMinorArithmetic.lean) supplies coverage for all continuous heights, and the [pointwise theorem](RepositoryIntermediateWideMinorSums.lean) connects the inequalities to the original numerator.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/minor-residues/check_boxes.py
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/minor-residues/check.py /tmp/lean-intermediate-wide-minors
```

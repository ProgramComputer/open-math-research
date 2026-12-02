# Intermediate minor residues on the wider circle

Take $251\le n\lt 10000$, $k\ge8$ and $20k\le n$. Let $r^2=s^2+\pi^2$ with $s\ge0$, and suppose $n(\pi/r)^2\ge1$. The circle may have radius up to $(1+3/k)r$. For positive nonprincipal pole index $j\ge1$, use $w_j=s+(2j+1)\pi i$. Define $T$ as the original generating numerator at argument $-\exp(-s)$.

An enclosed pole satisfies the pointwise bound

$$
\left(\frac r{|w_j|}\right)^n
\left|\frac{T(w_j)}{T(w_0)}\right|\le \exp(-3j).
$$

For any finite set $J$ of enclosed positive minor poles, put
$u_j=(T(w_j)/|T(w_0)|)(r/w_j)^{n+1}$. The [literal-sum theorem](RepositoryIntermediateWideMinorSums.lean) gives

$$
\left|\sum_{j\in J}u_j\right|\le\frac{1}{12},
\qquad
\left|\sum_{j\in J}\left(\frac r{w_j}-\frac s r\right)u_j\right|\le\frac{\pi}{4r}.
$$

## Exact certificate

Enclosure restricts the height to $5\le s\le315$ and the pole label to $2j+1<95$. For each adaptive rectangle in $k$ and $s$, use a lower bound on the radial logarithm from $\log(1+u)\ge2u/(2+u)$ and a lower bound on $n$ from the box, aspect and angle. The upper bound on the log-numerator chord uses the smaller of the actual pole-height and circle-radius estimates. Round the half-integral power up to an integer. The gamma mesh uses the Stirling peak plus the inverse mesh width, or a geometric tail bounded using the degree-ten Taylor sum.

The exact rational comparisons certify 1,590 pole inequalities on 358 rectangles. The remaining 29 rectangles have empty pole support. The worst upper bound on the logarithmic ratio divided by $j$ is at most $-3.006501$. The [split tree](IntermediateMinorArithmetic.lean) supplies coverage for all continuous heights, and the [pointwise theorem](RepositoryIntermediateWideMinorSums.lean) connects the inequalities to the original numerator.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/minor-residues/check_boxes.py
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/minor-residues/check.py /tmp/lean-intermediate-wide-minors
```

## Verification

The earlier hosted run verified the size-1000 version of
`RepositoryQuotientAudit.original_intermediate_wide_minor_sums`
at `73cd8a65e1e33c6c21b1991b538ba2efb4f7f6cd`. It used Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` and the supplying source
`46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. All 45 repository input
hashes match. The check replayed 29 modules with the bundled
`leanchecker` and audited 113 named declarations. The terminal theorem
uses `propext`, `Classical.choice`, and `Quot.sound`.
[Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46947072146) ·
[Independent source and scope review](https://github.com/ProgramComputer/open-math-research/pull/393#pullrequestreview-6157178472)

Artifact `15642337417` has archive SHA-256
`55f93308f349ce78301b0760d1ab2b5e2f947e6160247dce00f9855b401a8316`
and log SHA-256
`62015aa1065882f6e10c5f640eff3f118c854f5db84fdc86f7088d561a404a14`.

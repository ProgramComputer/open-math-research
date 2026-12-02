# Rational amplitude certificate for the two circles

The checker covers $1000\le n<10000$, $8\le k\le499$, $20k\le n$, and all heights $s\ge0$ with $n(\pi/r)^2\ge1$, where $r^2=s^2+\pi^2$. This last condition gives $s^2\le(n-1)\pi^2<315^2$. The 104 intervals $[u,v]=[a/2,b/2]$ cover $[0,315]$. The 57 cutoff groups $[K,L]$ cover every integer from 8 through 499. The checker accepts all 5,928 boxes. Its largest rational log bound is approximately $-5.014982261$.

The input is the normalized logarithmic series for the original numerator. A coefficient majorant $c_j$ bounds the absolute coefficient at degree $j$ in the variable scaled by the principal radius. The two-circle argument supplies the analytic relation between the circle error and these coefficient majorants.

## Coefficient majorants

Use $\pi_- = 314159/100000$ and $\pi_+ = 314160/100000$. Take an upper bound $R_+$ for $\sqrt{v^2+\pi_+^2}$. For an odd pole number $p$, take

$$
\rho_p \ge
\sqrt{\frac{v^2+\pi_-^2}{v^2+p^2\pi_-^2}}.
$$

The exact squared ratio for a height in the box increases with the height and decreases with $\pi$ for $p\ge1$. At degree one, use $c_1=R_+ q/(1+q)$ rounded up, where $q\ge\exp(-u)$. For $j\ge2$, the lattice candidate is the upward rounding of

$$
\frac{2}{j}\left(
  \sum_{p=1,3,\ldots,31}\rho_p^j+
  \frac{1+v^2/\pi_-^2}{62}\rho_{31}^{j-2}
\right).
$$

When $u\ge2$, also use the upward rounded Poisson candidate

$$
\frac{R_+^j}{j!}
\left(
\sum_{m=1}^{F}m^{j-1}e^{-mu}
+\frac{(F+1)^{j-1}e^{-(F+1)u}}{1-e^{-u/2}}
\right),
\qquad
F=\left\lceil\frac{2\cdot498+20}{u}\right\rceil+2.
$$

After $m=F$ the ratio of consecutive terms is at most $e^{-u/2}$. This follows from $(1+1/m)^{j-1}\le e^{(j-1)/m}$ and $mu\ge2j$. The checker uses the smaller available coefficient majorant.

Let $T(x)=\sum_{j=0}^{12}x^j/j!$. Reciprocals of $T(1/2)$ and $T(1/4)$ enclose $e^{-1/2}$ and $e^{-1/4}$ from above. Their powers give the enclosures at every lower endpoint. The Poisson term starts at degree one with $R_+e^{-mu}$, and increasing degree multiplies by $mR_+/j$. Relative dyadics keep a natural mantissa of about 64 bits and an integer binary exponent. For any signed shift $s$, rounding $A2^s/B$ up to an integer and attaching exponent $e-s$ bounds $(A/B)2^e$ from above. The shift is chosen from the integer bit lengths; its value does not enter the upper-bound justification. The code converts to a fixed $2^{-64}$ grid only when summing the degree under test. This avoids inflating a very small initial Poisson term before multiplying by the later powers. The square root calculation and all other upward or downward roundings use integer arithmetic.

## Box bounds

The isolated variant is selected if

$$
1+\frac{8\pi_-^2}{v^2+\pi_-^2}>(1+4/K)^2.
$$

In that case use $g=3$ and bound the prefactor by $\max(4R_+^2/\pi_-,2LR_+/\pi_-)$. The other variant is the two-candidate circle, with $g=14/5$ and prefactor bounded by

$$
\max\left(4R_+^2/\pi_-,(200/3)LR_+/\pi_-,2R_+^3/\pi_-^3\right).
$$

The two-candidate bound is valid regardless of the isolation test. When the rational prefactor bound is at most $T(1/8)^m$, charge its logarithm by $P=m/8$. The Lean arithmetic rounds its sequence of thresholds downward before comparing against an upward rounded prefactor.

The amplitude cost $U$ sums $c_j((1+3/K)^j+1)$ for $1\le j<L$, with each factor rounded up. A rational radial penalty is

$$
D=\max\left(
\frac{\max(1000,1+u^2/\pi_+^2)g}{L+g/2},
\frac{20Kg}{K+g/2}
\right).
$$

The lower logarithmic estimate is $\log(1+g/k)\ge g/(k+g/2)$. The first branch of $D$ uses the size lower bound from the height and the inequality $k\le L$. The second uses $n\ge20k$ and monotonicity of $kg/(k+g/2)$ in $k$. Every accepting box satisfies $P+U-D<-5$. Since $e^5>100$, this is sufficient for the circle error bound $1/100$.

## Reproduction

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/two-circles/check_rational.py
lean topics/long-cycle-excedances/aspect-20/middle/two-circles/RationalAmplitudeArithmetic.lean
```

The Python decisions use exact integers and rational numbers. The approximate largest log bound is diagnostic. The Lean reader computes the same bounds, with conservative fixed-point rounding of the prefactor thresholds. Connecting the numerical reader to the analytic two-circle and original-row statements uses separate real inequalities.

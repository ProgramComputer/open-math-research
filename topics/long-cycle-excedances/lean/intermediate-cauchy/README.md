# Adjacent Fourier boundary terms at intermediate sizes

For $1000\le n<10000$, $8\le k\le99$ and $100k\le n$, the proposed theorem bounds both boundary terms for the original strict-excedance enumerators on a single circle. It applies to 427,500 size–cutoff pairs. Let $s\ge0$, $r=|s+i\pi|$, $S=\pi/r$, $C=s/r$ and assume $nS^2\ge1$. Write $F_j$ for the normalized Fourier coefficients of the original trace on the selected radius $R$ and $W=r(r/R)^n/(2|T(s+i\pi)|)$, where $T$ is the original numerator. Then

$$
W|F_n|<1/25,\qquad W\left|(r/R)F_{n+1}-CF_n\right|<S/25.
$$

The two terms concern the old and actual next row at the same cutoff. The enclosed nonprincipal residues are a separate input to the interlacing proof. [Original-row theorem](IntermediateCauchyOriginal.lean) · [Minor-pole estimates](https://github.com/ProgramComputer/open-math-research/pull/388)

The squared-radius gap gives distance at least $r/n$ from every pole. Both that distance and $nS^2\ge1$ allow the original numerator amplitude estimate with the fixed upper size $10000$. The oscillatory integral still has frequencies $n$ and $n+1$. For $R^2=r^2(1+a/k)$, with $a\ge48/25$, the logarithmic midpoint bound gives

$$
\log(R/r)\ge b/k,\qquad b=87/100\ \text{for }k\ge10,\qquad b=17/20\ \text{for }8\le k\le9.
$$

The supplied numerator logarithm has upper bound $M=32,60,65$ on the respective cutoff ranges $50$–$99$, $10$–$49$ and $8$–$9$. For $k\ge10$, $bn/k-M\ge87-60=27$. For $k\le9$, $n/k\ge1000/9>110$, giving a larger margin. Since $e^{27}>5\cdot10^{11}$, the scaled uniform bound is strictly below $1/5000$. The successor contrast costs at most twice this amount, and $S\ge1/100$. [Logarithmic estimate](IntermediateCauchyDecay.lean) · [Paired integral estimate](IntermediateCauchyPair.lean)

## Reproduction

The research pin is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The combined verification is pending.

```sh
python3 -B topics/long-cycle-excedances/lean/intermediate-cauchy/check.py --plan
python3 -Bu topics/long-cycle-excedances/lean/intermediate-cauchy/check.py /tmp/long-cycle-intermediate-cauchy
```

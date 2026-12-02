# The determinant budget between the first split and aspect four

For the unweighted strict-excedance rows, the two intervals $2k\le n\le3k$ and $3k\le n\le4k$ lie between the [first-split theorem](../lean/early-first-split/README.md) and the [bounded-aspect theorem](../lean/angular-interlacing/verification.md). Here $n$ is the smaller row size. For $n\ge10000$ and $n\sin^2\theta\ge6/5$ with $\sin\theta>0$, the following computation tests whether the already verified table for $n\le6k$ gives a positive determinant budget on both intervals.

Write $A=73/4$, $u=A/(k\sin\theta)$, and let $X$ be the upper endpoint of the aspect interval. The angle and size hypotheses give $(Xk\sin\theta)^2\ge12000$. Consequently $u\le1/2$ at $X=3$ and $u\le73/109$ at $X=4$. An error with at least two occupied primitives has two factors of the primitive scale. Retaining the second factor of $u$ and using the actual support $b+5\le5X$ in the multiple-primitive contribution gives the following ceilings. All costs and margin floors are in millionths. The lower bound for the principal contribution is $54/55$.

| Aspect interval | Principal error | Other poles | Regular numerator | Single cutoff term | Multiple cutoff terms | Margin floor |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $[2,3]$ | 240088 | 209938 | 41004 | 8311 | 462780 | 19697 |
| $[3,4]$ | 102766 | 146758 | 17375 | 2078 | 567168 | 145673 |

The checker recomputes all 241 integer product counts and compares each with the literal Lean array. The pole moment envelopes, radii and linear subtraction are those of the existing upper-six table. The regular single-primitive weights are $1$ and $1/4$, respectively. Charging only one factor of $u$ for the multiple-primitive term exhausts the available margin on both intervals. The rational calculation establishes feasibility of the tightened estimate. The deduction for the original permutations still needs the analytic inequality for that term, the cutoff-weight estimate and their composition with the root-transfer theorem.

From the repository root run

~~~sh
python3 -IB topics/long-cycle-excedances/sine-comparison/check-small-aspect-cost.py
~~~

[Existing determinant proof and analytic inputs](../lean/paired-profile/README.md) · [Original conjecture and formalization record](https://github.com/ProgramComputer/open-math-research/issues/4)

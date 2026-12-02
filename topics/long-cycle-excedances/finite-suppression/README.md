# Exact rectangles for intermediate exterior suppression

Write $\alpha_p=[t^p]E_{n,k}(t)/p^n$, where $E_{n,k}$ counts strict excedances of permutations whose cycles all have length at least $k$. The suppression comparison for an exterior rank $h$ is

$$
150\exp\left(-\frac{n}{(h+1)^2}\right)
\max\left(\frac{\alpha_h}{\alpha_{h+1}},\frac{\alpha_{h+1}}{\alpha_h}\right)<1.
$$

The range is $251\le n\le999$, $8\le k$, $2k\le n$, and $1\le h\le\lfloor7\sqrt n/20\rfloor$. The factor-five coefficient ratio bound and a degree-20 Taylor lower bound for the exponential cover 1,953,479 triples. Twenty rectangles cover the other 21,850 triples. The largest rational upper estimate for a rectangle is below $993156216/10^9$, at $h=6$, $294\le n\le298$, $43\le k\le47$. The [checked table](suppression-boxes.json) gives the corner choices and coverage.

## Corner bounds

Fix the number of colors $p$. Write $F(n,p,k)$ for the fraction of words and permutations of their colors whose color cycles each receive at least $k$ labels. Appending a label to a word can only increase the cycle loads, so $F$ increases with $n$. Raising the load threshold decreases $F$. Thus the lower and upper estimates for $F$ in a rectangle use the corners $(n_{\mathrm{lo}},k_{\mathrm{hi}})$ and $(n_{\mathrm{hi}},k_{\mathrm{lo}})$, respectively.

For a rough color-cycle cutoff $b$, start with the probability that every color cycle has at least $b$ colors. For the lower bound, subtract the expected number of cycles of size at least $b$ with load below $k$. For the upper bound, add the expected number of cycles of size below $b$ with load at least $k$. Each term is an exact binomial tail multiplied by the expected count $1/j$ of cycles of size $j$. The lower bounds can also use $1/p$, the probability of a single color cycle. The upper bounds can use the rejection event that the color of a marked label is fixed and its load is too small. Its probability is $1/p$ times the probability that $\mathrm{Bin}(n-1,1/p)<k-1$.

The original coefficient obeys $F-2n(1-1/p)^n\le\alpha_p\le F$. The error decreases for $n\ge p$, so its lower-corner value bounds it throughout the rectangle. For the exponential comparison the smallest row in each rectangle suffices. The executable arithmetic compares the two cross-products with rational Taylor sums and checks the denominator floors are positive.

## Reproduce the exact checks

```sh
python3 -B topics/long-cycle-excedances/finite-suppression/check_boxes.py
```

This standalone Python check reconstructs the rational endpoint inequalities and checks that the rectangles and the factor-five thresholds have the stated coverage. The mathematical transfer from those inequalities to the original coefficients uses the counting and monotonicity arguments above. The standalone script evaluates the auxiliary bounds.

## Lean theorem and verification

[SuppressionComplete.lean](SuppressionComplete.lean) states the result as
`RepositoryQuotientAudit.original_small_intermediate_suppression` for
the coefficients of the original `LongCycles.enumerator`.
[SuppressionArithmetic.lean](SuppressionArithmetic.lean) checks positivity,
both strict cross-products, and coverage. The remaining modules connect
the rational bounds to the normalized original coefficient.

```sh
python3 -B topics/long-cycle-excedances/finite-suppression/check.py --plan
python3 -Bu topics/long-cycle-excedances/finite-suppression/check.py /tmp/lean-finite-suppression
```

The hosted run checked source commit
`7fc3367c1a1b2134bbd99d238200d58d629c1553` with Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
It compiled 44 repository modules, replayed seven modules with the bundled
`leanchecker`, and audited 13 declarations. The terminal theorem uses
`propext`, `Classical.choice`, and `Quot.sound`.
[Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46935150967) ·
[Independent source and scope review](https://github.com/ProgramComputer/open-math-research/pull/383#pullrequestreview-6156149118)

The verification report is artifact `15635078435`. Its log SHA-256 is
`1775a190b708b39987b1530e3b7dbc80ca3105e038559bc291e47e359ad70585`.
The common-pin import archive SHA-256 is
`000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`.
Source and compiler-input hashes match for the closure with the existing
`LongCycleRunColors` identifier compatibility port.

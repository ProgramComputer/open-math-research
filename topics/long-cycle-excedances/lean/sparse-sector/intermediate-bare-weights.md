# Bare weights in the intermediate exterior window

Let $h\ge1$, $\rho>0$, and $u=\rho(h/(h+1))^n$. Assume

$$
\max(\rho,1/\rho)\exp(-n/(h+1)^2)<1/150.
$$

At the left endpoint, every $j\le h$ satisfies

$$
\frac{j^n}{(17u/20)^{h-j}}\le h^n(1/125)^{h-j}.
$$

At the right endpoint, every $j\ge h+1$ satisfies

$$
j^n(23u/20)^{j-(h+1)}\le(h+1)^n(1/125)^{j-(h+1)}.
$$

Increasing the positive argument decreases the left weight. Decreasing it decreases the right weight. These endpoint estimates therefore bound the bare weights throughout $[17u/20,23u/20]$.

The proof uses the existing pure-power comparisons at arbitrary ranks. Their common geometric factor is $(1-1/(h+1)^2)^n$, which is at most $\exp(-n/(h+1)^2)$. The left multiplier $20/(17\rho)$ and the right multiplier $(23/20)\rho$ give adjacent bounds below $(20/17)/150$ and $(23/20)/150$, respectively. Both are below $1/125$. [Pure-power comparison](AdaptiveFrontBounds.lean) · [General budgets and intermediate endpoints](AdaptiveFrontWeights.lean)

## Verification

Run from the repository root with Lean 4.33.1 on the path and a fresh build directory.

```sh
python3 -Bu topics/long-cycle-excedances/lean/sparse-sector/check-intermediate-bare.py /path/to/bare-weight-check
```

The hosted run used Lean compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The three planned repository sources matched the compiled input hashes. Lean's bundled checker replayed `AdaptiveFrontBounds` and `AdaptiveFrontWeights`. All 16 named declarations used only `propext`, `Classical.choice` and `Quot.sound`. The log has SHA-256 `e0f16b6831c3498037b8a19fc9b9097e10c76a37ae9bd9f3c8a1f3088a4fc51d`. [Proof source](https://github.com/ProgramComputer/open-math-research/commit/395cf1468d854e86fe6cbfb93cf54d18c4e5f553) · [Hosted audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46902926947)

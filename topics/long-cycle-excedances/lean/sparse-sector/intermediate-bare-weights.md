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

The pinned Lean build and replay are pending.

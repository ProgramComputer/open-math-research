# Independent review of threshold admission under forced priority routing

29 December 2026. Agent-assisted blind mathematical and readability review of the anonymous eight-page manuscript. I read the supplied TeX, inspected each rendered PDF page and consulted the primary sources. I completed the following judgment before inspecting any formal proof files. I did not inspect other reviews or repository materials.

**Verdict.** Theorem 1 settles the threshold-policy existence conjecture in [Chong, Henderson and Lewis, 25 November 2016, §5.2, p. 11](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=11) and [§7, pp. 15–16](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=15) for both infinite-horizon criteria. I found no mathematical gap in the proof. The manuscript is accessible to a graduate reader after small corrections to the source locator and directional language below. Its conclusion requires neither finite-horizon single crossing nor a prescription for all possible ties.

## Source and exposition corrections

- On manuscript p. 2, keep p. 11 for the policy conjecture. The repeated implication (10) appears on **printed p. 12** in both the [2016](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=12) and [2017](https://people.orie.cornell.edu/melewis/pubs/strict-priority.pdf#page=12) versions. Equation (3) on p. 6 supplies the discount factor in the actual admission test.
- In the abstract, say that the marginal value of a free A server **can decrease as A fills**. The two values in Example 5.1 refute nondecreasing behavior. A decreasing pair alone is still monotone. On p. 2 say that the exchange benefit **never increases** as B fills. Lemma 4 permits equality, for example when both arrival rates vanish.
- For the roadmap on pp. 2 and 5, say that a negative path can end on the bottom **or on the right below the positive endpoint**. The two paths may end on the same side. This ordering explains why the right-column calculation is needed. For historical context, the one-pool case $b=0$ was already credited to Miller in [Proposition 5.1, p. 9](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=9).

## Page-by-page checks

**1.** The forced routing, common exponential service rate, bounded rewards and discrete objectives agree with [§3, pp. 4–6](https://people.orie.cornell.edu/shane/pubs/chohenlew17.pdf#page=4). Measuring time in mean service units and dividing by $\Lambda$ preserves all event probabilities. The manuscript allows additional low-arrival actions. Its optimal rule belongs to the original decision class.

**2.** The last feasible accepted index is $t-1$, with $-1$ for rejecting every low arrival at full B. The source's extra index $a$ cannot add an action at total capacity. I independently evaluated the $t=0$ policy in Example 5.1 by rational elimination of the 87 discounted linear equations and checked every feasible low action at each state. The discounted marginal costs round to $1.069262$ and $1.061080$, both above $0.9$. This supports the motivation. No numerical assumption enters the theorem.

**3.** The substitution $V=\alpha v_\alpha$ and cancellation of the dummy transition give the stated $\delta$. For $m=a+b>0$, the block argument gives $\Pr_s(\tau>nm)\le(1-\Lambda^{-m})^n$. Both the pre-hit reward and the discount loss on continuation lie in $[0,P\mathbb E_s\tau]$, so the absolute difference has the same bound. The centered subsequence and telescoping inequality justify the average claim even for competitors without convergent averages. Conditioning allows randomization and observed history. No irreducibility assumption is needed.

**4.** The minimum in $W$ and both auxiliary boundaries of $G$ follow from the arrival comparisons. The last-row identity transfers the upper bound to the auxiliary boundary. Differencing in $j$ adds one to the diagonal coefficient, so the nonnegative boundary data exclude a negative minimum. This also covers $b=1$, when the last comparison suffices.

**5.** The reference recursion cancels the residual on each positive row and leaves a negative source below. The worked example gives $d_1=1/2$, $d_0=2$ and $R_0=11/2$. The auxiliary column uses exactly the high-arrival difference as A fills.

**6.** Figure 1 clearly distinguishes sources, admission comparisons and the corner value. The secant slope argument works at equal inputs and at $P=r$. In (11), replacing the last upward contribution $(h+\ell)q$ by $hq+\ell r$ gives the required positive correction. Every term is nondecreasing, including when the only right-column equation is on row zero.

**7.** The signed crossing count is invariant along each off-path edge. A vertical comparison uses a row segment excluding the endpoint column. The prepended edge puts the starting endpoint above the grid. These facts also justify the bottom and right endpoint counts when the positive path revisits the boundary. Strict increase or decrease gives termination. The first strict rejection defines a valid cutoff through ties. For $b=0$ a positive path must traverse all later columns to the corner. The cases $a=0$, zero arrival rates and $\alpha=0$ cause no division by zero.

**8.** The separate formal-scope discussion keeps the mathematical proof self-contained. I checked the authors, date, journal, pagination and DOI against the [publisher record](https://doi.org/10.1017/S0269964817000195). My statement comparison uses the dated Cornell manuscripts. All pages, displays and the figure were legible, with no visible clipping or unresolved references.

## Subsequent comparison with the Lean statement

After recording my written verdict, I inspected the 17 supplied Lean files for the statement, local imports and correspondence with §6. This was a source-level review. I did not run Lean, perform an axiom audit or replay a proof export.

**Scope.** `Resolution.lean` states `Routing.resolution : Routing.Claim`. The claim in `RoutingClaim.lean` imports only `Mathlib.Algebra.Order.Archimedean.Real.Basic`. Its system assumptions are exactly the manuscript's normalized capacities, rates, reward inequalities and positive event rate. The proof imports `Existence`, `Signs` and `PolicyLimit`. Their local dependencies were all supplied. I found no admitted steps or extra axiom declarations in the supplied modules.

**Decisions and rewards.** `Policy` uses a time index and two occupancy counts. `high` forces A before B. `low` uses B first if the Boolean action accepts. Either Boolean at full capacity implements the same dummy transition. In `step`, the two arrival terms, two departure terms and unchanged-state term have exactly the weights in the uniformized model. At zero occupancy the corresponding departure weight is zero. The recursion `total` starts from zero, shifts the policy forward one epoch and discounts only the continuation. This computes the expected truncated reward in §3 of the primary source by conditioning on the first event.

**Quantifiers.** For each system and factor, one threshold at most the A capacity is chosen before the initial state. The threshold comparison uses strict inequality on the busy A count. In `optimal` the eventual upper bound is uniform in competing policies and includes the threshold itself. Together with the lower bound this proves convergence for the threshold and domination of competitors' upper limits. The factor one encodes expected reward divided by horizon length. The eventual comparison is unaffected by the value at horizon zero. `PolicyLimit` treats zero discount separately and uses a common average gain across states. `Barrier`, `Dirichlet` and `Existence` agree with the normalization and perturbation described in §6.

**Conclusion.** The statement covers the original deterministic, time-dependent decision rules in the discrete model. No structural or optimality premise is assumed. For clarity in §6, list all three choices outside the formal policy class together. These are using A when B is free, randomization, and decisions based on the observed history beyond time and current occupancy. The written argument covers them. The Lean statement starts with the discrete transition model and makes no separate claim to prove continuous-time uniformization.

## Coordinator response

The revised abstract says which direction can fail. The introduction uses weak monotonicity for the exchange value. Both roadmaps identify the two possible locations for a negative endpoint. The text gives the printed page of (10), cites the one-pool result and identifies all three policy extensions in §6. The independent kernel checks and separate statement comparison are in the [verification record](verification.md).

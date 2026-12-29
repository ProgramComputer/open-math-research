# Independent check of the finite-population optimum

**Verdict, 29 December 2026 UTC.** The proposed formula holds for every positive integer budget $`b`$ from the specified initial state. I checked the upper bound by taking a limit of expected state-action frequencies and allowing unequal alternating cohorts. A stationary controller attains it. With the zero terminal multiplier, LP-update attains exactly $`3/4`$ for every horizon of at least two. At horizon one this value is attainable but depends on tie breaking.

This is an agent-assisted mathematical review with independent exact computations. I was given the proposed formula. The finite optimum and sharp LP-update values in this report have no claimed Lean or Rocq verification. The control definitions are from Gast and Narasimha, [COLT 2025, §§2–4, pp. 3–7](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=3), with [rounding in Appendix B.1, pp. 18–19](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=18).

## Model and answer

There are $`2b`$ identical arms. At most $`b`$ can be active each period. A two-letter destination in the table gives independent fair draws between its two states, one draw per arm. Each cell gives the destination and the immediate reward.

| State | Passive | Active |
| --- | --- | --- |
| $`A`$ | $`AB,1`$ | $`D,0`$ |
| $`B`$ | $`D,0`$ | $`AB,1`$ |
| $`D`$ | $`D,0`$ | $`D,1`$ |
| $`W`$ | $`GH,7/8`$ | $`AB,1`$ |
| $`G`$ | $`AB,1`$ | $`W,7/8`$ |
| $`H`$ | $`W,7/8`$ | $`AB,1`$ |

The initial counts are $`b`$ in $`W`$ and $`b`$ in $`G`$. Write $`X_j`$ for a binomial random variable with $`j`$ independent fair trials. For $`0\le h\le b`$ define

$$
F_b(h)=2b-\frac h4-\mathbb E[(X_b-h)_+].
$$

The maximum expected average reward per arm among stationary feasible policies is

$$
V^{2b}_{\mathrm{opt}}=\frac1{2b}\max_{h=0,\ldots,b} F_b(h).
$$

The parameter $`h`$ counts each of two groups that alternate between $`W`$ and $`G,H`$. Preserving these $`2h`$ arms costs $`h/4`$ compared with unit reward. The second loss counts $`D`$ arms left unpaid when the other groups require many activations.

## 1. Reduction to invariant count distributions

Use each state letter for its count. Set $`p=W`$, $`q=G+H`$, $`l=A+B`$, $`s=p+q`$ and $`d=2b-s-l`$. Let $`u`$ count arms moving from $`W,G,H`$ to $`A,B`$, and let $`v`$ count arms moving from $`A,B`$ to $`D`$. Conditional on the present counts and the active counts by state, these numbers are deterministic. Then $`s'=s-u`$, $`l'=l+u-v`$, so

$$
2s'+l'=2s+l-u-v.
$$

Under any nonanticipating feasible controller, consider a subsequence of times along which the expected reward per arm averaged to that time tends to its limsup. On the finite set of count and action pairs, the expected empirical probability vectors admit a convergent further subsequence. Each transition depends on the current pair only. The discrepancy between the average successor distribution and the average current distribution is the difference of the final and initial distributions divided by the averaging time. It tends to zero. The limiting count marginal is therefore invariant under the action frequencies in the joint limit. Its expected reward is the chosen limsup.

At invariance the displayed nonnegative loss $`u+v`$ has mean zero. Thus every positive-mass action preserves both groups. The controller must choose passive $`A`$, active $`B`$, passive $`W`$, active $`G`$ and passive $`H`$. Only $`D`$ admits a choice. Consequently $`(p,q,l)`$ maps to $`(q,p,l)`$, and the marginal weights of these two triples agree.

Conditional on a current state and action, the successor triple is deterministic. The $`l'`$ individual $`AB`$ draws and the $`q'`$ individual $`GH`$ draws are independent and fair. Their label law depends only on the successor triple. Mixing over all ways to reach that triple does not change the law. At invariance, conditional on $`(p,q,l)`$, the current count $`B+G`$ thus has distribution $`X_{l+q}`$. This conditioning precedes action selection. In particular $`B+G=l+q`$ has positive probability, so $`l+q\le b`$. The other phase gives $`l+p\le b`$.

## 2. Unequal cohorts cannot improve the optimum

The best preserving action activates $`\min(d,b-B-G)`$ arms in $`D`$. Its expected total reward, conditional on the triple, is

$$
R(p,q,l)=2b-\frac{p+q}{8}-\mathbb E[(X_{l+q}+c-p)_+],
\qquad c=b-l-q\ge0.
$$

Indeed, $`d=b+c-p`$ and the residual budget is $`b-B-G`$. The unpaid $`D`$ count is the positive part of their difference.

Append $`c`$ independent fair trials to the $`l+q`$ trials. The additional successes are at most $`c`$, so $`X_b\le X_{l+q}+c`$ in this coupling. This bounds the phase loss from below by $`\mathbb E[(X_b-p)_+]`$. Apply the same argument after interchanging $`p,q`$. Equal phase weights then give

$$
\frac{R(p,q,l)+R(q,p,l)}2
\le\frac{F_b(p)+F_b(q)}2\le\max_h F_b(h).
$$

This argument includes fixed triples $`p=q`$ as well as arbitrary invariant mixtures. Since the initial subsequence was chosen for its limsup, the bound applies to every start and also to history-dependent controllers.

## 3. A stationary controller attains each balanced value

Fix $`h`$ and write $`k=b-h`$. Use this rule on the observed counts, choosing any fixed order among arms within a state.

1. At $`W=G=b`$ activate $`k`$ arms in $`W`$ and $`h`$ in $`G`$.
2. When $`p=q=h`$ and $`l\ge k`$, activate all $`G`$, then $`\min(B,k)`$ arms in $`B`$, then as many $`D`$ as the remaining budget permits. All other arms are passive.
3. At other states choose passivity.

The two specified cases agree if they overlap, which can happen only for $`h=b`$. Since $`G\le h`$, the second rule meets the hard budget. The initial action produces $`(h,h,2k)`$. Later $`p=q=h`$ persists and $`l'=A+\min(B,k)`$ belongs to $`[k,l]`$. When all $`l`$ live labels are $`B`$ the next live count is $`k`$. At every fresh draw the conditional probability of this event is at least $`2^{-2b}`$. The hitting time of $`l=k`$ thus has finite expectation, including when $`k=0`$ where the target is reached immediately.

Thereafter the triple is $`(h,h,k)`$, the number of $`D`$ arms is $`k`$, and fresh mandatory demand has law $`X_b`$. The conditional expected total reward is $`F_b(h)`$. More precisely, once the next triple is known to be the target, the labels drawn for it are fresh. The expected number of earlier periods is bounded independently of the averaging time. Their normalized contribution vanishes, proving the required gain from the original start.

## 4. Choosing the cohort size

Since $`F_b(h+1)-F_b(h)=\Pr(X_b\ge h+1)-1/4`$, the smallest maximizing $`h`$ is the lower $`3/4`$ quantile of $`X_b`$. When the distribution function at this integer equals $`3/4`$, the next integer is also optimal.

The expected positive part is at least $`(b/2-h)_+`$ by convexity. Therefore $`h/4+\mathbb E[(X_b-h)_+]\ge b/8`$. Conversely, $`h=\lceil b/2\rceil`$ gives a loss of at most $`b/8+1/8+\sqrt b/4`$, since the mean positive deviation from the mean is half the mean absolute deviation and the standard deviation is $`\sqrt b/2`$. Thus the optimal per-arm gain tends to $`15/16`$. It equals $`7/8`$ for $`b=1,2`$ and exceeds $`7/8`$ for $`b\ge3`$, as witnessed by $`h=b-1`$ in the latter case.

## 5. Exact LP-update reward for zero terminal price

At the initial state the fluid action activating all $`W`$ and no $`G`$ earns one per arm. It places half the mass in each of $`A,B`$, where the stationary action activating just $`B`$ sustains one. Every optimal positive-horizon plan must therefore attain one on its first step. This forces the displayed counts, which are integral and unchanged by rounding. All later states lie in the closed subsystem $`A,B,D`$.

Work in units of arms, allowing real fluid counts. In a symmetric fluid state with $`A=B=l/2`$, every future reward is at most $`b+l/2`$ because the live mass cannot grow and after every transition the two live labels have equal mass. Activating all $`B`$ and $`b-l/2`$ arms in $`D`$ attains this bound forever. There are $`2b-l`$ arms in $`D`$, so that action is feasible.

At an arbitrary observed risky state, let $`a,j,e`$ be the active quantities in $`A,B,D`$. The reward is $`A-a+j+e`$ and the next live mass is $`A-a+j`$. The horizon-$`\tau`$ objective therefore equals

$$
A-a+j+e+(\tau-1)\left(b+\frac{A-a+j}{2}\right).
$$

Both the current reward and next live mass are simultaneously maximized by $`a=0`$, $`j=\min(B,b)`$ and $`e=\min(D,b-j)`$. If $`\tau\ge2`$, every optimum must attain both maxima, forcing this unique triple. It is integral. Rounding cannot change its counts.

Starting at $`l=2b`$ after the first transition, choosing $`B`$ first makes $`l'=A+\min(B,b)`$ stay between $`b`$ and $`l`$. As in §3, an all-$`B`$ draw brings the successor to $`l=b`$ in finite expected time. Thereafter $`A`$ has mean $`b/2`$, all $`B`$ are served and the $`b`$ arms in $`D`$ fill the remaining places. The mean total reward is $`b+b/2`$, giving exactly $`3/4`$ per arm.

At $`\tau=1`$, the same implementation also earns $`3/4`$. No implementation can exceed this limiting gain from the stated start. The invariant argument in §1 now has $`p=q=0`$, $`l\le b`$. The best preserving action earns at most $`b+\mathbb E A=b+l/2\le3b/2`$. There are other immediate maximizers. Serving $`D`$ before $`B`$ is optimal for the one-step fluid objective. Each all-$`B`$ draw then reduces $`l`$ to $`(l-b)_+`$, with $`l`$ nonincreasing at other times. Two such draws suffice for absorption in the all-$`D`$ state in finite expected time. This selection earns $`1/2`$ per arm.

## 6. Why the multiplier qualification matters

The zero flow vector and zero budget price are optimal because the stationary $`A,B`$ law earns one per arm and no reward exceeds one. The following comparison concerns other optimal dual vectors of the stationary LP.

**A valid short-horizon exception.** Set $`\lambda=1/8`$ on $`W,G,H`$ and zero elsewhere. Take budget price zero and gain one. In the three safe states both actions earn one including their next-state potential. On $`A,B,D`$ the corresponding scores are at most one. Thus $`r_i^a+P_i^a\lambda\le1+\lambda_i`$ everywhere, and the stationary primal value one proves optimality of this normalized flow dual. At horizon one, activating only $`G`$ from a state with $`W=G+H=b`$ attains a score of one per arm and preserves this condition. The actual reward is $`7/8`$ every period. These controls are integral. The example uses dual inequalities, with strict slack on the safe states. It does not assert Bellman equality there. It rules out a $`3/4`$ upper bound simultaneously for all optimal LP multipliers and all horizons.

**Every fixed optimal dual eventually forces the same first move.** For an optimal dual with price $`\nu\ge0`$ and flow vector $`\lambda`$, put $`c=(\lambda_A+\lambda_B)/2`$. The two occupied pairs in the unit-reward stationary law are tight, so $`g+\nu/2=1`$ and $`\lambda_A-\lambda_B=\nu`$. The passive $`B`$ inequality gives $`\lambda_D-c\le1-\nu\le1`$. In fluid fractions let $`s_j`$ be the total safe mass after $`j`$ steps, and $`d_j`$ the mass in $`D`$. Initially $`s_0=1`$ and $`d_0=0`$. At each step the shortfall from unit reward equals $`s_{j+1}/8+d_{j+1}-d_j+z_j(D,0)`$, where the last term is the passive mass at $`D`$. Dropping this nonnegative term gives the bound below. At positive horizons the two live masses are equal. With $`M=\max_{i\in\{W,G,H\}}(\lambda_i-c)`$ the full fluid objective is at most

$$
\tau+c-(1-\lambda_D+c)d_\tau
-\frac18\sum_{j=1}^{\tau}(s_j-s_\tau)-(\tau/8-M)s_\tau.
$$

The unit-reward plan attains $`\tau+c`$. If $`\tau>8M`$, an optimal plan must have $`s_\tau=0`$ and then $`s_1=0`$ because safe mass cannot increase. This forces the same initial counts as above. The closed-subsystem upper bound of $`3/4`$ follows without assumptions on subsequent selection. The threshold may depend on the fixed multiplier.

## Reproduction

Run [finite.py](finite.py) with Python 3.10 or later and assertions enabled. It uses only the standard library.

```sh
python3 finite.py
```

The script reconstructs all twelve state-action rows. For small populations it enumerates every vector of state and active counts. It checks nonincrease of $`2s+l`$, the preserving actions and the maximum preserving reward after averaging over independently drawn labels. It checks the initial maximizing action and the two distinct choices on $`A,B,D`$, including horizons with 1, 2 and 7 further steps. For larger populations it evaluates the exact phase formulas, including unequal cohorts and the quantile rule. The controller checks use all labels at each tested triple. Arithmetic uses integers and Python fractions.

| Population | Number of state-action count vectors | Optimal gain per arm | Maximizing $`h`$ |
| ---: | ---: | ---: | --- |
| 2 | 57 | $`7/8`$ | 1 |
| 4 | 903 | $`7/8`$ | 1, 2 |
| 6 | 7,756 | $`43/48`$ | 2 |
| 8 | 45,729 | $`115/128`$ | 3 |
| 10 | 208,110 | $`289/320`$ | 3 |

Expected final output follows.

```text
PASS: 262555 state-action count vectors for b=1..5
PASS: 7006 balanced-controller states for b=1..10
PASS: 111264 recurrent phase triples for b=1..32
PASS: B-first and D-first count checks on the risky subsystem
PASS: safe-price Bellman inequalities and the 7/8 controller for b=1..32
```

These are finite diagnostics. The arguments above establish the unrestricted claims.

**Coordinator correction.** The first review draft omitted passive mass at $`D`$ from the loss identity in §6. Including this term and then dropping it gives the same objective inequality. The blind reviewer independently checked the identity with this term, as used in Proposition 7.

# Blind mathematical and readability review

Agent-assisted review, 28 December 2026. I read the anonymized manuscript and the supplied primary source first. I reached the mathematical judgment below before reading the seven Lean files. I had no role in developing the argument.

**Judgment.** The proposed example disproves Conjecture 1 of Dheeraj Narasimha and Nicolas Gast, [arXiv:2511.08097v2, §4.1, p. 14](https://arxiv.org/pdf/2511.08097v2#page=14), for the uniform choice of the horizon in (15). It also contradicts the lower bound in [Theorem 9, (21), p. 18](https://arxiv.org/pdf/2511.08097v2#page=18) under the stated Assumption 1. I found no mathematical gap. This judgment concerns the relaxation benchmark $g^\star$. It leaves open the performance comparison with $`V_{\mathrm{OPT}}`$ in (17) and does not rule out an instance-dependent horizon in Theorem 5.

## Reconstruction from the source

**Admissibility.** Pages 6–7 impose a hard upper bound on the number activated. Equation (1) gives the product transition law conditional on the state and joint action, and (2) averages expected reward over time and arms. Take any positive even $N$, budget $b=N/2$, and $0<\delta\le 1/2$. In state order $A,B,D$, put $U=(1/2,1/2,0)$ and $d=(0,0,1)$. The passive rows are $U,d,\delta U+(1-\delta)d$. The active rows are $d,U,d$. The reward vector for either action is $(1,1,0)$. These are valid rows and rewards. The model allows the arms to have different parameters, with no requirement of pairwise differences. The proposed distinct-reward variant also works. Adding $i/(16N)$ only at $D$ increases any per-arm average by at most $1/16$ while keeping every reward at most one.

**Overlap.** Equation (14) on p. 12 minimizes over fixed action words, even if a policy may observe intermediate states. After one letter the live mass is $r\in\lbrace 0,\delta,1\rbrace$, split equally between $A$ and $B$. The second letter leaves live mass $r/2$ plus $(1-r)\delta$ for a passive second letter or zero additional mass for an active one. Thus each row has at least $1/2$ at $D$. The two passive steps also give positive mass to both live states from every start. Word $11$ from $D$ and word $00$ from $A$ give $d$ and $(U+d)/2$, so the minimum equals $1/2$ for every $\delta$. In fact $`\rho_1=0`$ by comparing the two passive rows from $A,B$, so $k=2$ is also the first possible witness. Feedback that protects each live label is outside this minimization.

**Stationary program and prices.** In (4)–(6) on p. 8, assign each arm probabilities $1/2$ on $(A,0)$ and $(B,1)$. Its incoming and outgoing marginals are both $U$. Its mean activation is $1/2$ and payoff is one. Over the product of probability simplices alone, the normalized objective is at most one. Consequently the Lagrangian at zero balance and budget multipliers already has supremum equal to the feasible value. This certifies optimality of those multipliers without a uniqueness assertion. Zero obeys the normalization and choice of any fixed optimal solution in Definition 1 and footnote 1 on p. 9.

**Hard-budget obstruction.** Condition on the history and feasible action. Let $Y$ be the next state, $R$ the number of recoveries, and $F$ the set with no $A$ label. Each coordinate avoids $A$ with probability at least $1/2$, so $\Pr(Y\in F)\ge p=2^{-N}$ by (1). Also $\mathbb E R\le N\delta$. If the current state $s$ is in $F$, at most $b$ currently live arms can survive. Otherwise at most $m(s)$ can survive, where $m$ counts live arms. For $`L=(m-b)_{+}`$ and $`H=\mathbf 1_{F^c}L`$ this gives $L(Y)\le H(s)+R$ almost surely. In the inequality for $H(Y)$ the factor $`\mathbf 1_{F^c}(Y)`$ multiplies a fixed $H(s)$, while its product with $R$ is at most $R$. This is why no independence of demand and recovery is needed.

With $W=L+H/p$, the coefficient on $H(s)$ after adding expectations is $1+(1-p)/p=1/p$. Together with $m(s)\le b+L(s)$ this gives

$$
m(s)+\mathbb E W(Y)\le b+W(s)+N\delta(1+1/p).
$$

Averaging over actions, summing in time and dropping the nonnegative terminal potential bounds the expected average by $`1/2+\delta(1+1/p)+W(s_0)/(NT)`$. The limit in time is taken for each fixed $N$. With $\delta=p/32$ the upper limit is at most $9/16$, from every start and for every policy, including the two schedules on pp. 11–12 and 17–18. As a small independent arithmetic check, I enumerated the product outcomes with rational arithmetic at $N=2,4$. All 27 and 891 feasible state–action pairs, respectively, satisfied this one-step inequality. The argument above covers arbitrary even $N$.

**Quantifiers and constants.** I checked the rendered equations (15) and (21). Set $\epsilon=1/8$, $\alpha=1/2$, $k=2$, $`\rho_k=1/2`$, maximum state count three, and $\mu=0$. The rounding term vanishes, the square-root coefficient inside the parentheses is $21$, and the segment constant is $B=20$, so $B/\epsilon=160$. Fix any proposed horizon $\tau$ first. With $c=\sqrt{\pi/2}$ choose an integer $M>4(\tau/2+160)21c$ and $N=2M^2$. Then $\sqrt{\pi/N}=c/M$. Both penalties are strictly below $1/4$, so both claims would require a reward strictly above $5/8$. Even the distinct-reward variant has upper limit at most $5/8$. The variation of $\delta$ with $N$ is allowed because the proposed horizon may depend only on the listed parameters, all fixed here.

The additional claim for $\delta=o(2^{-N})$ follows for positive recovery rates. Protect the $B$ labels in a fixed set of $b$ arms and use passivity elsewhere. A reserved arm initially at $D$ has probability $(1-\delta)^t$ of still being there after $t$ steps, and a recovered reserved arm remains live. The limiting contribution of the reserved arms is $1/2$. The upper estimate tends to the same value.

## Supplementary paper-only refinement

I separately reviewed the supplied sharp-limit corollary for $\delta=2^{-N}/32$. It is correct and improves the earlier sufficient rate $\delta=o(2^{-N})$ to include the actual counterexample family. This is a paper-only refinement.

Given the history through the action at $t-1$, the transitions factor by coordinate. Conditioning further on any possible set of live arms at time $t$ restricts each coordinate separately. Every positive live mass divides equally between $A$ and $B$. Thus the selected live coordinates are independent fair draws. Starting at $t=1$ and marking by index, before using the current labels, are both essential.

Write $`D_t`$ for the number of live arms lost between $t$ and $t+1$, and $`R_t`$ for the number recovered. If the marked arms and $j$ others all require activation, at least $j$ of those arms must fail. The events counted for different unmarked arms may overlap. Linearity alone gives $`\mathbb E D_t\ge 2^{-b-1}\mathbb E[(m_t-b)_{+}]`$. The identity $`m_{t+1}=m_t-D_t+R_t`$ and $`\mathbb E R_t\le N\delta`$ give

$$
2^{-b-1}\sum_{t=1}^{T-1}\mathbb E[(m_t-b)_{+}]
\le \mathbb E[m_1-m_T]+(T-1)N\delta
\le N+(T-1)N\delta.
$$

After dividing by $NT$, adding the contribution of time zero and passing to the upper limit, the reward per arm is at most $1/2+2^{b+1}\delta=1/2+2^{-N/2}/16$. The reserved arms supply a matching limiting lower bound by averaging their expected rewards in time at fixed $N$. The proof is concise and explains the index choice well. For precision, write “upper limit of expected time-averaged reward per arm” and mention the live-count identity before the first displayed inequality.

## Readability

The manuscript gives a graduate reader the scheduling mechanism before the algebra, presents all rows together and explains the distinction between fixed words and observed labels. The roadmap, two-arm example, separation of the delayed loss from the drift estimate, and explicit order of limits make the proof easy to audit. The constants and deductions can be checked without the formal files. No additional technical machinery or notation table is needed.

I suggest three small clarifications.

- Call $D$ a failed or nonpaying state. The word “inactive” could imply that action 1 is forbidden there. In the example say explicitly that $N=2$.
- Before defining $W$, note that the excess survives the delay with probability at most $1-p$, so weight $w$ solves $1+(1-p)w=w$. This motivates $1/p$. Then mention that $\delta=p/32$ offsets that same factor.
- In the abstract, identify the fixed-horizon LP-update policy when first referring to the two policies. In the verification section, say explicitly that the Lean conclusion concerns any existing limiting gain and also gives a uniform-in-time additive bound. The separate upper-limit formulation follows on paper.

## Formal scope

I compared the source definitions, statement and proof text after completing the independent mathematical review.

- `BQuestion.lean` implements the table, fixed-word product, minimum by lower bound and witness, and the normalized stationary program via an attained sum $N$ and a universal simplex bound. `BArm.lean` supplies both LP certificates, row validity, passive positivity and the exact overlap. The interpretation as zero optimal prices follows directly from the unconstrained simplex bound.
- The recursive `joint` implements the finite product expectation. State and action lengths agree on feasible inputs. `Schedule` allows any time-indexed randomized state feedback on the finite joint action set. `total` uses current-state reward and advances the time index. `Gain` expresses the limit in (2) with the positive denominators cleared. `BJoint.lean` and `BDrift.lean` bound the recovery count and probability of no $A$ and establish the drift. The auxiliary count also covers formally possible outputs of zero probability, which does not alter the expectation bound.
- `BGain.lean` gives the finite-time estimate and the bound for every existing limiting gain. `BResolution.lean` proves `Bandit.resolution` against `Bandit.Counterexample` in `BClaim.lean`. The order is arbitrary $\tau,c\ge0$ with $\tau$ natural, followed by the choice of $M,\delta$, then every feasible schedule and start. The population subsequence $2M^2$ suffices for both contradictions. The source gives the numerical specialization of both inequalities, with the substitution $c=\sqrt{\pi/2}$ made in the manuscript.
- The proof needs no analysis of LP solver choices because the upper bound applies to all feasible schedules. It does not assert existence of a limit for every schedule. The all-history conditioning argument, distinct rewards and recovery-rate limit remain paper extensions as disclosed. I found no substantive mismatch with the stated Lean scope.

This was a blind source comparison. I did not rebuild Lean, audit exported axioms or replay a kernel export. Those checks require a separate verification record. My primary-source and bibliographic review was limited to the supplied Narasimha–Gast version.

## Response after review

The revised paper identifies both policies in the abstract, explains that both actions are available at the nonpaying state, and specifies the two-arm example. Section 3 now derives the weight before the drift lemma and explains the recovery scale. The limit argument conditions only on positive-probability outcomes, states the live-count identity and identifies the averaged quantity. Section 5 distinguishes the formal finite-time and gain bounds from the upper-limit deduction. A separate print of the elaborated statement confirmed that the horizon is cast to a real before division. The [verification record](verification.md) reports the rebuild and replays.

# Blind review of the Gaussian KG-index counterexample

**Verdict.** The proposed proof disproves Edwards, Fearnhead and Glazebrook’s Conjecture 18 as stated. It violates the upper bound on the relative learning bonus and exhibits both policy failures with strict inequalities. I found no mathematical gap. The supplied Lean statement covers a single counterexample, which suffices for the conjecture. The wider discount interval is a result of the written proof.

This was an independent, agent-assisted blind review. I had no role in developing the argument. I checked the original paper and the anonymized manuscript before reading the nine Lean files. I received no earlier verdicts. I did not compile the files, run an axiom audit or replay an export.

## Original claim and model

I used Edwards, Fearnhead and Glazebrook, [arXiv:1607.05970v2, §6, Conjecture 18, printed p. 21](https://arxiv.org/pdf/1607.05970v2#page=22). The same claim appears in [v1 at the same location](https://arxiv.org/pdf/1607.05970v1#page=22). I checked the prior and update in [§2.1](https://arxiv.org/pdf/1607.05970v2#page=3), the charge definitions and limits in [§4, equations (4.7)–(4.10)](https://arxiv.org/pdf/1607.05970v2#page=12), and the Gaussian assumptions, Definitions 14–15 and Proposition 17 in [§6](https://arxiv.org/pdf/1607.05970v2#page=18).

The setting is two independent arms, unit observation variance, infinite horizon and a common discount strictly between zero and one. EFG's condition for KGI requires $0\le K_1-K_2\le G_1-G_2$ in particular at precisions one and two. Here the subscripts are precisions. Ordinary KG and KGI differ. The example concerns KGI. A reversed upper inequality suffices to refute the condition. The additional switch argument is necessary to refute index consistency directly. Proposition 17 itself is a sufficient implication and is unaffected.

## Reconstruction from the definitions

1. With hyperparameters $(\Sigma,n)$ and $\mu=\Sigma/n$, the new mean is $(\Sigma+Y)/(n+1)$. The increment is $(Y-\mu)/(n+1)$. Its conditional distribution is centered Gaussian of variance $(1+1/n)/(n+1)^2=1/[n(n+1)]$. During a fixed block this law depends only on the deterministic precision at each step, so the increments are independent. Their variances telescope to $s_q(n)^2=1/n-1/(n+q)$. The charge enters only as $x=\mu-\lambda$.

2. EFG's unrestricted recursion uses an option to retire immediately. With $t+1$ periods left, KGI instead values a first pull followed by a final choice for the remaining $t$ periods. Thus its future multiplier is $\gamma A_t$, with $A_t=(1-\gamma^t)/(1-\gamma)$. For both recursions, induction gives nonnegative values that increase weakly with the horizon. At horizon $t$ each is nondecreasing and $A_t$-Lipschitz in $x$. Linear growth ensures integrability. Once a uniform stopping charge is supplied, the zero sets are nonempty closed upper intervals bounded below by zero. Their minima increase weakly to finite limits.

3. Let $Z$ be standard normal. With $M(u)=\mathbb E[(Z-u)^+]$ and $\gamma=z/(z+M(z))$, one has $\gamma M(z)/(1-\gamma)=z$. Positivity, continuity and decrease of $M$ give an increasing continuous map of $[64,\infty)$ onto the claimed discount interval, since $M(z)/z\to0$. For KGI the centered value at charge $s_1(n)u$ is $s_1(n)[-u+\gamma A_t M(u)]^+$. This vanishes for $u=z$ at every horizon and is eventually positive for each $u<z$. Hence $K_n=s_1(n)z$.

4. Revealing the mean before play bounds the unrestricted value by $A_t\mathbb E[(x+Z/\sqrt n)^+]$. The induction uses $s_1(n)^2+1/(n+1)=1/n$ and $\mathbb E[(x+Z/\sqrt n)^+]\ge x^+$. The key sharper bound charges the **first pull before revelation** and applies this estimate only to continuation. At charge $z/\sqrt n$ it gives zero at every horizon. Hence $G_n\le z/\sqrt n$.

5. Committing to $q$ pulls at initial mean zero costs $A_q\lambda$ in expectation. The conditional expected reward of each subsequent pull, if the player commits, is the updated mean. At charge $\lambda=a s_q(n)z$ the policy's limiting value divided by $s_q(n)z$ is therefore

$$
-a A_q+\gamma^{q-1}\frac{M(az)}{M(z)}.
$$

For $q=256$ and $a=997/1000$ the translated density ratio on the positive half-line is at least $\exp((1-a^2)64^2/2)=\exp(12.269568)>10^4$. The quadratic majorant gives $M(z)\le1/(4z)$ and hence $1-\gamma\le1/256$. Bernoulli's inequality gives $\gamma^{255}\ge\gamma^{256}\ge81/256>1/4$. The positive term exceeds $2500$ against a cost of at most $256$. Positivity thus holds at a finite horizon and implies a strict lower bound on the limiting charge. No interchange of an optimum and a limit is required.

6. I checked the arithmetic independently. Here $s_{256}(2)^2=64/129$ and $997^2\cdot64=63616576>63571716=702^2\cdot129$. Also $2\cdot707^2=999698<10^6$ and $6\cdot817^2=4004934>4\cdot10^6$. It follows that

$$
G_1-G_2<0.298z<0.2985z<K_1-K_2.
$$

7. At $z=64$, use EFG's states $(\Sigma_1,n_1)=(0,1)$ and $(\Sigma_2,n_2)=(4776/125,2)$. The second mean is $2388/125$. GI and the greedy rule strictly prefer arm two, while KGI strictly prefers arm one. Its observation $Y$ has law $N(0,2)$. For $4768/125<Y<4776/125$ the updated first mean satisfies $G_1-G_2<Y/2<2388/125$. Its GI has risen, yet at the now equal precisions KGI switches to arm two. The interval has positive probability. The same reasoning works on the manuscript's scaled interval for every $z\ge64$. Neither tie-breaking nor an individual zero-probability observation affects the result.

## Lean source scope

`KGClaim.lean` defines the centered predictive update by convolution of the centered Gaussian prior and unit noise, then division by $n+1$. This is EFG’s state transition. The update rule is part of the model. The density derivation of conjugacy is on paper. The specification uses $V$ at $t+1$ and $W$ at $t$ for the same horizon, as $W$ counts the remaining periods. `IsBonus` requires actual least zero charges and their limit. The statement imposes no unproved bounds on the bonuses.

I traced `KGCall`, `KGRegular`, `KGDynamics`, `KGBlock`, `KGTail`, `KGCompare` and `KGThreshold` through `KGResolution`. The proof sources address Gaussian scaling and addition, integrability, least charges, convergence, the information and sampling bounds, the shifted tail and the strict comparison. In particular, the formal lower estimate uses $\gamma^{256}\ge1/4$ and $M(64)/(1-\gamma)\ge64$, giving a gain of at least $160000$ before division by $64$. This suffices with the same slack.

`Bonus.resolution` targets `Bonus.Claim`. Its witness uses $z=64$ and $m=2388/125$. The variable in the measured event is the updated mean $Y/2$. The event contains the nonempty interval $(G_1-G_2,m)$ under a nondegenerate Gaussian. The claim encodes exactly the strict inequalities for the two decisions and the GI increase. I saw no missing mathematical premise, placeholder proof or added axiom in the supplied source. The statement does not quantify over the full discount interval or specify the narrower rational observation interval. The manuscript accurately distinguishes these scopes. This is a source-level assessment only.

## Exposition

The paper is readable independently of Lean at a strong graduate level. The opening comparison of the two falling standard deviations motivates both the choice of precisions and the direction of each bound. The explanation of the small sacrifice in the charge makes the large tail gain understandable. The worked observation distinguishes a point from an event, and the final qualification about unusually patient agents avoids a misleading practical conclusion. The discussion of [Russo, Theorem 1 and §§3.3–3.4](https://djrusso.github.io/docs/gittins.pdf#page=3) correctly credits the revealed-mean and sampling comparisons. The proof derives its own finite estimates.

Two optional clarifications would help. Say “satisfies the sufficient condition of Proposition 17” in the opening conjecture paragraph to distinguish the condition from the implication. In the verification paragraph, identify the Lean event variable as $Y/2$ so readers can compare it immediately with the worked observation. I found no substantive readability objection or hidden deduction requiring revision.

## Editorial follow-up

The coordinator clarified the sufficient condition in Section 1 and identified the updated mean in Section 5. These edits leave the proof unchanged. The Lean files match the source seen by the reviewer.

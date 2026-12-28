# Independent reconstruction of the bandit counterexample

28 December 2026 · Agent-assisted review for [issue #824](https://github.com/ProgramComputer/open-math-research/issues/824)

**Judgment.** I find the counterexample valid for Conjecture 1 with the bound in (15) and for the separate bound in (21). I checked the [proposed argument](../paper.tex) against Dheeraj Narasimha and Nicolas Gast, [arXiv:2511.08097v2](https://arxiv.org/pdf/2511.08097v2#page=14), 1 September 2026. I wrote [a separate exact checker](reproduce.py) from the model and the proposed family. I knew the proposed argument's provenance. This review covers the mathematics and the independent computation. It does not audit the Lean proof.

## Which gap matters?

The [model, pp. 6–7](https://arxiv.org/pdf/2511.08097v2#page=6) requires a hard activation budget at each step. Conditional on the realized action, equation (1) gives a product of transition rows. Equation (2) normalizes expected reward by both population and time. The decision can couple the arms, so an unconditional product calculation would be invalid.

The comparison in [Theorem 5, (15)](https://arxiv.org/pdf/2511.08097v2#page=13) and [Theorem 9, (21)](https://arxiv.org/pdf/2511.08097v2#page=18) uses the stationary relaxation $g^\star$ from [(4)–(6), p. 8](https://arxiv.org/pdf/2511.08097v2#page=8). Both policies must respect the realized budget, as required by [Algorithm 2, p. 54](https://arxiv.org/pdf/2511.08097v2#page=54). Thus it suffices to bound every feasible decision. The result does not determine the gap $V_{\mathrm{OPT}}-V_{\mathrm{LP}}$ in (17), where both policies face the hard budget.

## Reconstructing the instance

Use positive even $N$, budget $b=N/2$, $p=2^{-N}$ and $\delta=p/32$. States $A,B$ pay one and $D$ pays zero. The next state is a fresh fair $A$ or $B$ after passivity in $A$ or activation in $B$. The opposite action sends a live arm to $D$. At $D$, passivity gives a fresh live draw with probability $\delta$ and activation keeps the arm at $D$.

Each arm can place mass $1/2$ on each of $(A,0),(B,1)$. Both transition rows return the same state distribution, so the mass balances. This uses exactly $b$ activations in expectation and gives reward one. The objective remains at most one over all products of per-arm probability simplices, even after dropping (5) and (6). Zero prices on these constraints therefore give an optimal dual bound. The resulting $\mu=0$ satisfies the normalization and choice rule in [Definition 1, p. 9](https://arxiv.org/pdf/2511.08097v2#page=9). The model permits identical arms. Distinct bonuses $i/(16N)$ at $D$, for $1\le i\le N$, retain this certificate and add at most $1/16$ to the hard-budget reward.

For [equation (14), p. 12](https://arxiv.org/pdf/2511.08097v2#page=12), the second action is fixed in advance. A live draw survives that action with probability $1/2$, while $D$ becomes live with probability at most $\delta$. Thus every two-step row has at least half its mass at $D$. For the passive word, both possible intermediate cases have positive chances of producing either live label, so every entry is positive. Word $11$ from $D$ and word $00$ from $A$ share exactly half their mass, all at $D$. Hence $\rho_2=1/2$ for every population. Feedback that waits for the first draw before deciding whether to activate is outside the word minimum.

## Checking the upper bound independently

Fix the history and realized action. Let $Y$ be the next configuration, $m$ the live count, $L=(m-b)_+$ and $H=L$ if any label is $A$, with $H=0$ otherwise. For each possible next live set of size $j$, the $2^j$ labelings have equal probability by the product law. Consequently the manuscript's potential $W=L+H/p$ satisfies

$$
\mathbb E[W(Y)\mid \text{next live set}]
=(j-b)_+\bigl[1+(1-2^{-j})/p\bigr]\le (j-b)_+/p.
$$

With $R$ recoveries, $L(Y)\le H(s)+R$ in every outcome. Indeed, if there is no current $A$, at most $b$ live arms can survive. Otherwise at most $m(s)$ can survive. Using $\mathbb E R\le N\delta$ now gives

$$
m(s)+\mathbb E W(Y)\le b+L(s)+H(s)/p+N\delta/p
=b+W(s)+N\delta/p.
$$

This argument allows dependence between recoveries and the next labels. It holds conditionally for each feasible action, hence also after averaging over a randomized action. On summing over $T$ steps, the intermediate potentials cancel, leaving an upper bound of $1/2+\delta/p+[W(S_0)-\mathbb E W(S_T)]/(NT)$ for the normalized gain. First send $T$ to infinity with $N$ fixed. Nonnegativity of $W$ gives the upper limit $17/32$, which also proves the required $9/16$. The relaxation gap is therefore at least $15/32$ for the base family. This sharpening is a paper check.

There is a second check on the manuscript's limiting claim. At time $t\ge1$, given the history through the preceding action and the current live set of size $j$, demand for activation among live arms is $X_j\sim\mathrm{Bin}(j,1/2)$. Put $d_j=\mathbb E(X_j-b)_+$. Adding one fair draw gives

$$
d_{j+1}-d_j=\tfrac12\Pr(X_j\ge b)\ge 2^{-b-1}\qquad(j\ge b),
$$

since the first $b$ draws might all require activation. Thus $d_j\ge2^{-b-1}(j-b)_+$. At least the excess demand is lost, regardless of the action. Telescoping the live count from time one bounds the limiting reward by $1/2+2^{b+1}\delta=1/2+2^{-N/2}/16$. Reserving $b$ arms and activating precisely the reserved arms in $B$ gives at least $1/2$ in the long run because each reserved arm eventually recovers and then remains live. This confirms convergence to $1/2$ along the specified changing family.

## Simultaneous numerical contradiction

Fix $\epsilon=1/8$. The state count, budget fraction and pair $(k,\rho_k)=(2,1/2)$ are constant. In both bounds the rounding term vanishes, and the common factor multiplying $\sqrt{\pi/N}$ is $(1+4)4+1=21$. The multipliers outside that coefficient are $\tau/2$ and $B/\epsilon=20/(1/8)=160$, respectively.

For any proposed integer horizon $\tau\ge1$, take $M=63\tau+20161$ and $N=2M^2$. Since $\sqrt{\pi/2}<3/2$, we have $M>4(\tau/2+160)21\sqrt{\pi/2}$. Each penalty is strictly below $1/4$, forcing reward strictly above $5/8$. Even $9/16+1/16$ falls short. This rules out the uniform horizon in Conjecture 1 and the segmented guarantee. An instance-dependent horizon in Theorem 5 and limits for fixed transition kernels are separate questions.

## Reproduction

Use Python 3.10 or later with its standard library. Run from the topic folder with assertions enabled.

~~~sh
python3 review/reproduce.py
~~~

The run on Python 3.13.5 exited successfully. It enumerated every state, every budget-feasible joint action and every positive-probability successor for the populations below. It used rational arithmetic with common integer denominators for the products. It checked each possible next live set for equal label weights, the recovery cost, both potential bounds and the binomial increments. Backward maximization with terminal value $W$ checked the telescoped inequality from every initial state for horizons one through five.

| Arms | Feasible state–action pairs | Positive transitions |
| ---: | ---: | ---: |
| 2 | 27 | 84 |
| 4 | 891 | 8,208 |
| 6 | 30,618 | 820,800 |
| Total | 31,536 | 829,092 |

The final output reports 829092 positive transitions and both penalty checks for 71 choices of $\tau$ from 1 through 64 and at 159, 160, 161, 319, 320, 321 and 1000000. These penalty checks use $\pi<4$ and squared rational bounds. They do not build large joint kernels. The general argument above supplies the quantifiers over all populations and horizons.

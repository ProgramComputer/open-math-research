# The Gaussian KG-index can abandon an improving arm

**ProgramComputer · 29 December 2026**

[Edwards, Fearnhead and Glazebrook, Conjecture 18](https://arxiv.org/pdf/1607.05970v2#page=22) concerns two independent Gaussian arms with unit observation variance, positive integer prior precisions and an infinite horizon with geometric discount. In their notation the prior is $N(\Sigma/n,1/n)$. Write $\mu=\Sigma/n$ for its mean. The Gittins index (GI) and the KG-index (KGI) have the forms $\mu+G_n$ and $\mu+K_n$.

The conjecture asserts $0\le K_i-K_j\le G_i-G_j$ for $i<j$. It would imply that KGI never chooses a lower-mean arm when GI chooses the higher mean, and that KGI keeps playing a chosen arm while its GI remains above its initial value. We give a counterexample to all three assertions. The switching argument follows the authors' Proposition 16 for other policies. The key step here is to reverse the bonus comparison for KGI.

## The counterexample

Let $Z$ be standard normal, write $x^+=\max(x,0)$, and set

$$
M(u)=\mathbb E[(Z-u)^+],\qquad
z\ge64,\qquad
\gamma=\frac{z}{z+M(z)}.
$$

This discount lies in $(0,1)$ and satisfies $\gamma M(z)/(1-\gamma)=z$. We will prove

$$
G_1-G_2<\frac{298}{1000}z<\frac{597}{2000}z<K_1-K_2.
$$

Use precisions one and two and means zero and $m=597z/2000$, respectively. The second arm has higher mean and higher GI. KGI selects the first arm. After its first reward $Y$, the chosen arm has mean $Y/2$ and precision two. On the event

$$
\frac{298}{1000}z<\frac Y2<m,
$$

its GI rises because $Y/2+G_2>G_1$. The KGI bonuses now agree and the second arm has higher mean, so KGI switches. The event has positive probability because $Y$ has law $N(0,2)$.

At $z=64$ the second mean is $2388/125$ and the reward interval is $(4768/125,4776/125)$. This example uses a discount extremely close to one. It gives no performance estimate at typical discounts.

## The one-arm calculations

A charge $\lambda$ per pull leaves expected net reward $x=\mu-\lambda$. A pull changes the prior mean to $(n\mu+Y)/(n+1)$ and the precision to $n+1$, by completing the square. Given the current state, $Y-\mu$ is centered Gaussian with variance $1+1/n$. The mean increment is therefore centered Gaussian with variance $1/[n(n+1)]$. After $q$ successive pulls, the posterior mean has variance

$$
s_q(n)^2=\sum_{j=0}^{q-1}\frac1{(n+j)(n+j+1)}
=\frac1n-\frac1{n+q}.
$$

The increments are independent because their conditional laws depend only on the pull count.

Put $A_t=(1-\gamma^t)/(1-\gamma)$, $h(x)=x^+$ and $(P_v f)(x)=\mathbb E[f(x+\sqrt v Z)]$. Gaussian averaging adds variances under composition. Write $V$ for the unrestricted stopping value and $W$ for the value when the second decision binds for the remaining horizon. [Equations (4.7)–(4.10), printed pp. 11–12](https://arxiv.org/pdf/1607.05970v2#page=12) give $V_0=0$ and

$$
\begin{aligned}
V_{t+1}(n,x)&=\big[x+\gamma(P_{s_1(n)^2}V_t(n+1,\cdot))(x)\big]^+,\\
W_{t+1}(n,x)&=\big[x+\gamma A_t(P_{s_1(n)^2}h)(x)\big]^+.
\end{aligned}
$$

The outer positive part permits immediate retirement. KGI imposes the commitment only inside the one-arm calculation. The policy compares freshly computed indices after each observation.

At mean zero the finite index is the minimum charge giving zero value at $x=-\lambda$. At mean $\mu$ it increases by $\mu$. The infinite bonuses are the limits of the centered finite indices. Both recursions are nondecreasing in horizon and in $x$, with Lipschitz constant at most $A_t$ in $x$ at horizon $t$. This follows by induction using $A_{t+1}=1+\gamma A_t$. The zero sets in the charge variable are closed upper intervals, bounded below by zero and nonempty by the bounds below. Their minima increase weakly to finite limits. Thus a charge with positive value at any finite horizon is strictly below the limiting index.

### One pull and full information

At $\lambda=s_1(n)u$, the centered value $W_{t+1}$ is

$$
s_1(n)[-u+\gamma A_tM(u)]^+.
$$

It vanishes at $u=z$ for every $t$. For $u<z$ the expression inside the brackets tends to a value at least $z-u>0$. Thus $K_n=z/\sqrt{n(n+1)}$.

Revealing the true mean for free gives the upper bound $V_t(n,x)\le A_t(P_{1/n}h)(x)$. Indeed, inserting this bound for the continuation value gives

$$
V_{t+1}(n,x)\le[x+\gamma A_t(P_{1/n}h)(x)]^+
\le A_{t+1}(P_{1/n}h)(x)
$$

since $s_1(n)^2+1/(n+1)=1/n$ and $(P_{1/n}h)(x)\ge\max(x,0)$. The induction starts at $V_0=0$. At $x=-z/\sqrt n$ the middle expression vanishes. Hence $G_n\le z/\sqrt n$.

### A lower bound from 256 pulls

The two GI comparisons use the methods of [Russo, §§3.3–3.4, pp. 275–277](https://djrusso.github.io/docs/gittins.pdf#page=4). We need $G_2>0.702z$. Taking $q=256$ samples gives $s_q(2)=\sqrt{64/129}$, large enough that even $a s_q(2)>0.702$ for $a=997/1000$. Reducing the standardized charge by this small fraction is enough to pay for exploration.

Start at mean zero, take $q$ samples, then play for all remaining $t$ periods if the updated mean exceeds the charge and retire otherwise. With $s=s_q(n)$, the expected net reward equals

$$
-A_q\lambda+\gamma^q A_t s M(\lambda/s).
$$

The first $q$ pulls each have unconditional mean zero. The updated mean has law $sZ$, giving the last term. At $\lambda=asz$, the displayed value divided by $sz$ tends as $t$ increases to

$$
-aA_q+\gamma^{q-1}\frac{M(az)}{M(z)}.
$$

Writing $\phi$ for the standard normal density gives $M(u)=\int_0^\infty r\phi(u+r)\thinspace dr$. For $r\ge0$,

$$
\frac{\phi(az+r)}{\phi(z+r)}
=\exp\left(\frac{1-a^2}{2}z^2+(1-a)zr\right)
\ge e^{12.269568}>10^4.
$$

Also $(r-z)^+\le r^2/(4z)$ for every real $r$ by expanding $(r-2z)^2\ge0$. Hence $M(z)\le1/(4z)\le1/4$ and $1-\gamma\le1/256$. Bernoulli's inequality gives $\gamma^{64}\ge3/4$, so $\gamma^{255}\ge(3/4)^4>1/4$. The gain in the limit exceeds $2500$ while $aA_q\le256$. The policy therefore gives positive value at some finite horizon, proving $G_n>a s_q(n)z$.

At precision two, $997^2\cdot64>702^2\cdot129$, so $G_2>0.702z$. Together with $G_1\le z$ this gives the required GI inequality. Since $1/\sqrt2>707/1000$ and $1/\sqrt6<817/2000$, subtracting gives $K_1-K_2>(597/2000)z$. This completes the proof.

## Verification and references

The [Lean statement](lean/KGClaim.lean) and [theorem](lean/KGResolution.lean) concern existence of the two-arm counterexample. The construction uses $z=64$. The full range $z\ge64$ and the particular subinterval of rewards above belong to the written proof. See the [verification record](verification.md), [manuscript](paper.pdf) and [LaTeX source](paper.tex).

- James Edwards, Paul Fearnhead and Kevin Glazebrook, [*On the Identification and Mitigation of Weaknesses in the Knowledge Gradient Policy for Multi-Armed Bandits*](https://doi.org/10.1017/S0269964816000279), Probability in the Engineering and Informational Sciences 31 (2017), 239–263. See §6, printed p. 21, PDF p. 22 in [v1, 20 July 2016](https://arxiv.org/pdf/1607.05970v1#page=22) and [v2, 17 October 2016](https://arxiv.org/pdf/1607.05970v2#page=22).
- Daniel Russo, [*Technical Note—A Note on the Equivalence of Upper Confidence Bounds and Gittins Indices for Patient Agents*](https://djrusso.github.io/docs/gittins.pdf#page=3), Operations Research 69 (2021), 273–278, doi:10.1287/opre.2020.1987. Theorem 1 concerns the asymptotics of each individual GI.

ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

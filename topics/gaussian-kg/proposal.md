# The Gaussian KG-index can abandon a rising arm

Proposed disproof of Edwards, Fearnhead and Glazebrook, [§6, Conjecture 18, printed p. 21](https://arxiv.org/pdf/1607.05970v2#page=21). This research note awaits independent review. No formal verification is claimed.

The KG-index (KGI) approximates each arm's Gittins index (GI) by allowing only one observation before a permanent decision. The important comparison for choosing an arm involves the *difference* of two bonuses. Underestimating both bonuses need not underestimate that difference. The first observation moves a posterior mean by a standard deviation of $1/\sqrt{n(n+1)}$ at prior precision $n$, whereas full information can move it by $1/\sqrt n$. When future rewards count almost as much as immediate rewards, the difference between these two scales grows from $n=1$ to $n=2$. We turn this small reversal into strict inequalities using an explicit finite number of exploratory pulls.

## Statement

Use independent arms with unit observation variance and Gaussian priors, as in [the original paper](https://doi.org/10.1017/S0269964816000279). For $Z\sim N(0,1)$ let $M(u)=\mathbb E[(Z-u)^+]$, with $x^+=\max(x,0)$. Fix any $z\ge64$ and take the infinite-horizon discount

$$
\gamma=\frac{z}{z+M(z)}.
$$

This lies strictly between zero and one. These discounts fill the interval from $64/(64+M(64))$ inclusive to one exclusive, since $M$ is positive, decreasing, continuous and bounded on the nonnegative axis. Write $G_n,K_n$ for the centered GI and KGI bonuses at this discount. An arm of mean $\mu$ and precision $n$ has indices $\mu+G_n$ and $\mu+K_n$.

**Theorem 1.** At precisions one and two the relative bonuses obey

$$
G_1-G_2<\frac{298}{1000}z<\frac{597}{2000}z<K_1-K_2.
$$

Consequently KGI can over-explore and then, with positive probability, switch away from an arm whose GI has just risen. This disproves the conjectured inequality and both policy properties. The explicit discount range is extremely close to one. The result makes no empirical claim about typical discounts.

## 1. The one-arm model

A prior $N(\mu,1/n)$ updated with one observation $Y$ of conditional law $N(\theta,1)$ has new mean $(n\mu+Y)/(n+1)$ and precision $n+1$, by completing the square in the joint density. The predictive law of $Y$ is $N(\mu,1+1/n)$. Thus the new mean conditional on the current state has law $N(\mu,1/[n(n+1)])$. After $q$ successive observations the new mean has law $N(\mu,s_q(n)^2)$, where

$$
s_q(n)^2=\frac1n-\frac1{n+q}=\frac{q}{n(n+q)}.
$$

Indeed, each mean increment is conditionally centered normal with variance fixed by the step number, independent of earlier increments. The variance sum telescopes.

For an activation charge $\lambda$, put $x=\mu-\lambda$, $A_t=\sum_{i=0}^{t-1}\gamma^i$, and let $P_v f(x)=\mathbb E[f(x+\sqrt v Z)]$. We have $P_0 f=f$, $P_uP_v=P_{u+v}$ and $P_v$ preserves affine functions. Write $h(x)=x^+$. Equations (4.7) and (4.9) of Edwards, Fearnhead and Glazebrook reduce to

$$
V_0(n,x)=0,\qquad
V_{t+1}(n,x)=\big[x+\gamma P_{s_1(n)^2}V_t(n+1,\cdot)(x)\big]^+,
$$

$$
W_{t+1}(n,x)=\big[x+\gamma A_t P_{s_1(n)^2}h(x)\big]^+.
$$

Here $V$ is the unrestricted finite-horizon value and $W$ the value with a permanent decision at the second epoch. In particular the charge only enters through $x$, giving the asserted translation formula for the indices. The recursions are nondecreasing in $x$ and the horizon, with Lipschitz constants in $x$ bounded by $A_{t+1}$ at horizon $t+1$, by induction. Thus all expectations below exist. Equations (4.8) and (4.10) define each finite-horizon index as the smallest charge giving zero value. The infinite-horizon index is the increasing limit of these indices. Accordingly a charge giving zero for every horizon is an upper bound, and one giving a positive value for some horizon is a strict lower bound.

**Lemma 1.** For all $n\ge1$,

$$
K_n=s_1(n)z,\qquad G_n\le z/\sqrt n.
$$

*Proof.* For $\lambda=s_1(n)u$ and mean zero, the expression inside the positive part of $W_{t+1}$ equals

$$
s_1(n)\big[-u+\gamma A_t M(u)\big].
$$

Since $\gamma M(z)/(1-\gamma)=z$, it is nonpositive at $u=z$ for every $t$. For any $u<z$ its limit is strictly positive, which gives the equality.

For the upper bound, even revealing the arm's true mean after one activation cannot reduce the value. To see this directly in the recursion, induction gives

$$
V_t(n,x)\le A_t P_{1/n}h(x).
$$

The induction step uses $s_1(n)^2+1/(n+1)=1/n$, $P_{1/n}h(x)\ge x$, and $A_{t+1}=1+\gamma A_t$. Retain the first step separately to obtain

$$
V_{t+1}(n,-\lambda)\le
\big[-\lambda+\gamma A_t P_{1/n}h(-\lambda)\big]^+.
$$

At $\lambda=z/\sqrt n$ this vanishes, proving the upper bound. $\square$

## 2. A fixed sampling lower bound

The revealed-mean upper bound and the strategy of sampling for a predetermined period before committing are classical. See [Daniel Russo, §§3.3–3.4, Lemmas 4–5](https://djrusso.github.io/docs/gittins.pdf) for bounds establishing sharp asymptotics for each GI. Here the comparison needs a simultaneous bound at several precisions. We choose a fixed sample size large enough to retain almost all the prior variance at precisions two and three. We pay for the initial samples by using a slightly smaller standardized charge. The Gaussian density gives an exponential gain for that small decrease.

**Lemma 2.** Put $q=256$ and $a=997/1000$. For every $n\ge1$,

$$
G_n>a s_q(n)z.
$$

*Proof.* Activate $q$ times regardless of outcomes, then play for the remaining $t$ periods exactly when the updated mean exceeds the charge. At prior mean zero the net expected value of this policy is

$$
-A_q\lambda+\gamma^q A_t s_q(n) M(\lambda/s_q(n)).
$$

Equivalently, this lower bound for $V_{q+t}$ follows by iterating the continuation part of the Bellman equation $q$ times, starting from $V_t(n+q,x)\ge A_t h(x)$, the value of playing throughout or retiring immediately. The continuation preserves the expected initial mean and the variances add.

At $\lambda=a s_q(n)z$, the limit as $t$ increases, divided by $s_q(n)z$, is

$$
-a A_q+\gamma^{q-1}\frac{M(az)}{M(z)}.
$$

For $\phi$ the standard normal density,

$$
M(u)=\int_0^\infty r\phi(u+r)\,dr,\qquad
\frac{\phi(az+r)}{\phi(z+r)}
=\exp\!\left(\frac{(1-a^2)z^2}{2}+(1-a)zr\right).
$$

The exponent exceeds 12 for $z\ge64$ and $r\ge0$. Therefore $M(az)\ge e^{12}M(z)$. Further, $M(z)\le \mathbb E|Z|\le1$ by Cauchy–Schwarz. Hence

$$
\gamma^{-255}=\left(1+\frac{M(z)}z\right)^{255}
\le e^{255/64}<e^4.
$$

The second term in the limit is consequently greater than $e^8>2^8=256$, while $a A_q\le q=256$. The positive limit ensures a positive finite-horizon value for some $t$. This proves the strict lower bound. $\square$

## 3. The two policy violations

*Proof of Theorem 1.* We have $s_{256}(2)^2=64/129$ and

$$
a\sqrt{64/129}>702/1000,\qquad
1/\sqrt2-1/\sqrt6>597/2000.
$$

For the first inequality, square the positive sides. For the second, use $1/\sqrt2>707/1000$ and $1/\sqrt6<817/2000$. The two lemmas now give all strict inequalities in Theorem 1.

Take means $\mu_1=0$, $\mu_2=597z/2000$ and precisions $n_1=1$, $n_2=2$. The second arm has higher mean and strictly higher GI, while KGI selects the first arm. This is over-exploration. After a first observation $Y$, take the event

$$
298z/1000<Y/2<597z/2000.
$$

It has positive probability since $Y\sim N(0,2)$ has strictly positive density. The first arm's new GI equals $Y/2+G_2>G_1$, yet KGI switches to the second arm. Both arms now have precision two, and the second arm retains the higher mean. This violates index consistency in Definition 15 with strict comparisons throughout. $\square$

For concrete parameters use $z=64$, $\mu_2=2388/125$ and $4768/125<Y<4776/125$. All parameters other than the exactly specified discount are rational.

## Sources and scope

- James Edwards, Paul Fearnhead and Kevin Glazebrook, [*On the Identification and Mitigation of Weaknesses in the Knowledge Gradient Policy for Multi-Armed Bandits*](https://doi.org/10.1017/S0269964816000279), Probability in the Engineering and Informational Sciences 31 (2017), 239–263. Numbering here follows [arXiv:1607.05970v2](https://arxiv.org/abs/1607.05970v2), 17 October 2016.
- Daniel Russo, [*Technical Note—A Note on the Equivalence of Upper Confidence Bounds and Gittins Indices for Patient Agents*](https://doi.org/10.1287/opre.2020.1987), Operations Research 69 (2021), 273–278. Theorem 1 describes the patient limit for individual Gittins indices. The proofs above use explicit finite inequalities and do not require an asymptotic error estimate.

The comparison is between KGI and GI. The paper's ordinary knowledge-gradient policy KG is distinct. The results do not characterize smaller discounts, claim optimality of any other approximation, or contradict the original no-dominated-arm theorem.

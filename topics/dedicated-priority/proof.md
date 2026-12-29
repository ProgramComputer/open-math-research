# Why giving the exclusive job priority costs more

See [Theorem 1 and the full proof](paper.pdf#page=2) for the three-server instance. The classes and servers are ordered as $A,B,C$, corresponding to indices $2,3,1$ in [Saghafian and Veatch](https://doi.org/10.1109/TAC.2015.2454771). Starting the first flexible server on the common job lets the second one take it over once its own job finishes. The alternative of leaving the common job to the specialist gives that job only a tenth of the service rate.

First remove arrivals. On every proper subset of the initial three jobs, all jobs can run at their fastest rates simultaneously. Their total discounted clearing cost is

$$
h(x)=x_A/5+x_B/7+3x_C/2.
$$

At $s=(1,1,1)$ three undominated assignments give excess costs over $h(s)$ of $1/10$, $1/7$ and $9/74$ by conditioning on the first completion. Only the best starts the first flexible server on the common class. Its advantage over the best action satisfying priority is $4/185$.

Now restore independent arrivals of rate $1/10000$ each. Let $V$ be the clearing cost and $g$ the holding cost per unit time. On binary states bracket the discounted cost with a lower comparison $L=V-1/1000$ and an upper comparison $U=V+1/200$ for the explicit policy. Elsewhere take $L=0$ and $U=g+1/200$. Lemma 3 checks the lower inequality for every action and the upper inequality for the policy in Table 1. The off-cube bound uses the fact that one arrival increases holding cost by at most three and a departure cannot increase it.

The lower comparison is bounded. Its discounted remainder tends to zero under iteration. Keep the first priority step in this calculation, since the policy loses precisely there. The policy in Table 1 starts by serving $C$ and $B$. In the paper’s discrete cost units the separation becomes

$$
J_\pi(s)-J_w(s)\ge
\frac{1525693}{70000}-\frac{302705181}{14000000}
=\frac{2433419}{14000000}.
$$

The proof covers every feasible stationary policy $\pi$ serving $A$ at $s$ and uses one explicit stationary witness $w$. See the [independent check](blind-review.md) for a second comparison by stopping at the first arrival.

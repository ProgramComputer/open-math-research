# Testing Whittle indexability in three states

[Chen, Liew and Shao, arXiv:2102.06384v2, §VII.B, p. 16](https://arxiv.org/pdf/2102.06384v2#page=16) ask whether the passive set remains nested for more than two states. [Issue #861](https://github.com/ProgramComputer/open-math-research/issues/861) tracks this proposal.

Use transition rows $(2,27,71)/100$, $(88,2,10)/100$ and $(98,1,1)/100$. The proposed reversal is at the third row of the cube of this matrix. For the quadratic penalty $1-b_1^2-b_2^2-b_3^2$, compare the prices $43/200$ and $47/200$. The proposed optimal waits after each observed state are $(4,1,4)$ and $(4,1,3)$ respectively.

## Average costs

For an upper bound, minimize the total penalty less the proposed gain per step until activation, add the price and the expected bias at the new observation, and restrict waiting times to at most five slots. If this function takes the three bias values at the three rows, a policy minimizing its one-step comparison attains at most the given gain.

For a lower bound on a stationary rule choosing the wrong action at the target, raise the third bias by $1/10000$ and the gain by $1/10000000$. Follow the rule until activation or four passive steps and force activation on step five. At the third row the wrong choice forbids the optimal wait. At all rows the terminal probability of observing the third state is at least $1/100$. The inequalities at wait five must also hold if waiting continues. A concavity argument on the hull of the rows of the fourth power is intended to certify all longer waits.

Both bounds should telescope under the original transition laws, so the comparison need not assume that an action in a transient state affects the long-run average. Independent review and verification are pending.

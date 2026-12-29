# A forced reversal in one optimal trajectory

[Van Oyen and Teneketzis, §3.2, p. 482](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=10) conjecture that each destination has a switching threshold depending on the other lengths. Fixing the current server location as well, the decision to switch to that destination should persist as its length increases.

Consider a tandem $A\to C\to B\to\mathrm{exit}$ with initial lengths $(3,1,1)$, deterministic unit service, $\alpha=\log 2$, holding rates $2\alpha(1,23,1)$ and setup fees $(1,1,13)$. Exact enumeration of all 2,112 feasible service words gives unique optimum CBBACACACBBB at $83605/2048$, with the runner-up at $83606/2048$. After C the server must choose B at $(3,0,2)$. After CBBACAC it must choose A at $(1,0,2)$. At both decisions it is at C. This would exclude a stationary optimal rule monotone in the destination length, even for this one initial vector.

## Short certificate

In the [switching fee model](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=4), let the lengths just before service at integer time $t$ be $(a,c,b)$. There are no outside arrivals. Write $H=a+23c+b$. The period cost including the job in service is

$$
2^{-t}K+\int_t^{t+1} e^{-\alpha u}2\alpha H\thinspace du
=2^{-t}(K+H),
$$

where $K$ vanishes on continuing at the same queue and otherwise is the entry fee, including the first setup. Every service reduces $3a+2c+b$ by one. The horizon is 12 and multiplying the total cost by 2048 converts every term to an integer.

The proposed word has scaled cost 83,605. Search all three possible next letters, using only nonempty queues. Stop at any prefix whose cost already exceeds 83,605 since all remaining terms are nonnegative. The sole word left at depth twelve is CBBACACACBBB. [Tree.lean](lean/Tree.lean) states the recursion and checks that it covers every feasible alternative. The forced actions at the two stated decision epochs violate upward switching.

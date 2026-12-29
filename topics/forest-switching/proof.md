# Switching to a longer queue can be strictly worse

[Van Oyen and Teneketzis, §3.2, p. 482](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=10) propose increasing incentive to enter a queue as that queue grows. Test the resulting threshold condition on actual decisions of an optimal stationary policy. With the same last queue and the other lengths fixed, entry to A at one positive length must persist at every larger length.

Use the [two objectives on pp. 476–477](https://web.eecs.umich.edu/~teneket/pubs/ForestNetworksWithSwitching-1994.pdf#page=4). All service and setup times below are deterministic. All jobs incur holding costs until they leave. A feasible service list chooses a nonempty queue at every step, with no preemption or idling. A unique minimum over these lists forces the same choices even if one allows randomization.

## Fees

Take $A\to C\to B\to\mathrm{exit}$, initial lengths $(3,1,1)$, unit service, $\alpha=\log 2$, rates $2\alpha(1,23,1)$ and entry fees $(1,1,13)$. For lengths $(a,c,b)$ let $H=a+23c+b$. At time $t$ the fee $K$ is due if switching or starting and zero otherwise. The discounted cost for this period is

$$
2^{-t}K+\int_t^{t+1} e^{-\alpha u}2\alpha H\thinspace du=2^{-t}(K+H).
$$

Every service reduces $3a+2c+b$ by one. After multiplication by 2048 every term is an integer. At each prefix of length $t$ try every nonempty queue and add $(K+H)2^{11-t}$. Discard any prefix costing more than 83,605 since future terms are nonnegative. At length twelve the sole surviving word is `CBBACACACBBB` at 83,605. [The search proof](lean/Tree.lean) checks all branches. The [all-size argument](paper.pdf#page=2) explains why the final job at A changes the preferred batch.

## Delays

Take $A\to C\to B\to D\to\mathrm{exit}$, lengths $(3,1,1,0)$, service times $(3,3,2,2)$, setup times $(2,1,4,2)$, rates $(2,3,1,5)$, zero fees and zero discount. Include the initial setup. Each action costs $(2a+3c+b+5d)$ times its service time plus any setup time, with the rate applied throughout both. Each service reduces $4a+3c+2b+d$ by one.

Begin at zero cost for the empty state. At every earlier state retain the two lowest costs with multiplicities among actions and their continuations, keeping a single cost if there is only one continuation. No discarded suffix can alter these two values since its own branch already supplies two lists costing no more. The [recursion](delay.py) gives 447 and 448. The unique minimum is `CBBDDAACCACBDBDBD`. The [paper](paper.pdf#page=6) gives all details and the [Lean certificate](lean/DelayTable.lean) checks the minimum and strict separation without trusting the program.

## Contradiction

In each list the server first empties C, then chooses B, with three jobs in A and two in B. Later, after `CBBACAC` or `CBBDDAACC` respectively, it again empties C but must choose A. Only the length of A has changed, to one. This contradicts the required implication. Each pair occurs within a single start. Both examples address the selection of a destination. They leave open a decision rule confined to interrupting a visit to a nonempty queue.

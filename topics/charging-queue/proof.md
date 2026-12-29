# A unit battery changes the optimal queue

Counterexample to Tian Zhang, Wei Chen, Zhu Han and Zhigang Cao, [arXiv:1301.2457v1, §IV.D, Conjecture 1, p. 5](https://arxiv.org/pdf/1301.2457v1#page=5). See the [source and overlap screen](sources.md) for the distinct 2014 conference claim awaiting review. No assertion here concerns the validity of that conference paper.

## Proposition

In the [one-block model of §§II–III](https://arxiv.org/pdf/1301.2457v1#page=3), take the demand per vehicle, duration of a slot and battery capacity all equal to one, and two charge points. Exactly one new vehicle arrives each slot. The renewable arrival $R$ is uniform on $\lbrace 0,1\rbrace$, and the grid price $P$ is uniform on $\lbrace 1,3\rbrace$. In each slot after slot zero, draw these two variables independently of each other and of the past. Fix the initial state $(Q,A,E_b,E_a,P)=(1,1,0,0,1)$. For an average grid cost cap of $7/8$, the exact optimal mean queue lengths are

$$
D_{\mathrm{full}}=1,\qquad D_{\mathrm{greedy}}=9/8.
$$

The first optimum allows both control variables in (6)–(7). The second forces the greedy battery dispatch of (23)–(25). Both minima are attained by stationary deterministic policies. The lower bounds allow randomized decisions depending on the full observed history.

The constant arrival process is a one-state ergodic chain. The other chains have strictly positive transition probabilities, with every row uniform. Fixing the initial state agrees with the conditional averages in (6)–(7). Write $q,b,r,p$ for the current queue, stored energy, observed renewable arrival and price. The available integer actions are $0\le k\le\min(q,2)$ and $0\le w\le b$. Equations (1), (4) and (5) give the next state and cost

$$
q'=q-k+1,\qquad b'=\min(1,b-w+r),\qquad c=p\max(0,k-w).
$$

Thus $q\ge1$ at every step, and $b$ is zero or one. The current renewable arrival becomes usable in the next slot. At every positive time, $q,b$ depend only on the past and are independent of $r,p$.

## Why reserving energy helps

If electricity is cheap and there is no replenishment, the controller can pay for the current vehicle from the grid and leave one battery unit for the next expensive slot. The reduced controller can preserve the battery only by leaving the vehicle in the queue. A comparison with the immediate-service policy would be insufficient. We must allow the reduced controller to change its service schedule arbitrarily.

## The full optimum

When $q=0$, set $k=w=0$. In every reachable slot, serve one vehicle. Use $w=b$ if $p=3$ or $r=1$, and $w=0$ otherwise. This keeps $q=1$. Conditional on $b$, in all positive slots the expected next stock is $1/2+b/4$. A refill sets the stock to one, and without a refill the current stock survives exactly when the price is low. The expected cost is $2-7b/4$, since on three of the four outcomes the battery saves, respectively, $3b,3b,b$.

Writing $u_i=\mathbb E[b_i]$, we have $u_{i+1}-2/3=(u_i-2/3)/4$ for $i\ge1$. Hence the expected cost converges to $5/6$, and its Cesàro mean has the same limit, strictly below $7/8$. Every policy has $q\ge1$, proving the first optimum.

## A lower bound on all reduced policies

With $w=\min(k,b)$ the number of grid units is $g=k-w$. The quantity $y=q-b$ counts queued vehicles beyond the available stored energy. Put $z=y-g$. If $k=0$, then $z=q-b$. If $k>0$, then $z=q-k$. In either case

$$
0\le z\le q'-1,\qquad y'=q'-b'\ge 1+z-r.
$$

A grid unit bought now reduces the future value of $y$ by one, so the mean price $2$ suggests a potential $2y$. Adding $q$ converts the current waiting penalty to a next-slot penalty. To dispense with any terminal assumption on queues, cap the queue term in the resulting expression and use the bounded potential

$$
V(q,b)=3\min(q,7)-2b.
$$

For $q\le6$ both $q$ and $q'$ are at most seven. In this range $V=q+2y$ and

$$
\begin{aligned}
c+q-1+V(q',b')-V(q,b)
&=pg+q'-1+2(y'-y)\\
&\ge 2(1-r)+(p-2)y+(3-p)z\\
&\ge 2(1-r)+(p-2)y.
\end{aligned}
$$

The last expression has conditional expectation one given $q,b$. It is independent of the choice of action, even when the action uses both $r$ and $p$. For $q\ge7$ the queue can fall by at most one and the battery can rise by at most one. Thus $V$ can fall by at most five, so $c+q-1+V(q',b')-V(q,b)\ge q-6\ge1$ pointwise. This explains the cutoff seven.

Taking expectations and summing from slot one to slot $N-1$ telescopes $V$. Because $1\le V\le21$, including slot zero leaves

$$
\sum_{i=0}^{N-1}\mathbb E[c_i+q_i]\ge 2N-22.
$$

If the limsup average expected cost is at most $7/8$, the liminf average expected queue is therefore at least $2-7/8=9/8$. No stability assumption about an arbitrary policy was used.

## Attaining the reduced bound

Postpone service exactly when $q=1$, $b=0$, $p=3$ and $r=1$. Otherwise serve $\min(q,2)$. Use $w=\min(k,b)$ throughout. The reachable states satisfy $q\in\lbrace 1,2\rbrace$, and $q=2$ implies $b=1$, since postponement occurs only with an incoming replenishment. We always have $b'=r$, including on the postponed step.

From slot two onwards $b$ is a fair bit. If $b=0$ then $q=1$, so the probability of postponement is $1/8$. From slot three onwards $\mathbb E[q]=9/8$. Writing $I$ for the indicator of postponement, we have $c=p(q-b)-3I$ on every reachable state. Therefore from slot three onwards

$$
\mathbb E[c]=2(9/8-1/2)-3/8=7/8.
$$

These expectations give the required long-run averages. This closes the gap to the lower bound and proves the second optimum. The difference concerns precisely the queue and cost criterion of the cited preprint. It is a statement about the model, without an estimate of field performance.

Both policies have a bounded queue and use $w\le k$ as in (12). The cost and queue potentials for the reduced rule are $2q-7b/4$ and $q-b/4$. They sum to $3q-2b$, the drift potential on the reachable states. Their conditional equalities are checked in the [manuscript](paper.pdf). See also the [formal statement](lean/EVClaim.lean), [verified theorem](lean/Resolution.lean), [verification record](verification.md) and [independent review](blind-review.md).

ProgramComputer used OpenAI Codex for research, formalization, exposition and verification.

# One test in advance

[The full paper](paper.pdf) proves Theorem 1, including the stronger state rule, sharpness in Proposition 3 and the finite decision table in Proposition 5. This page gives the argument for the [original conjecture](https://www.ee.columbia.edu/~egc/webpapers/Two-Atom.pdf#page=12).

Each job independently requires one slot with probability $p$, otherwise $k+1$. The first unit of service reveals its remaining length $Y$, either zero or $k$. A state consists of $n$ fresh jobs and a multiset $D$ of positive known residual lengths. Each slot serves as many distinct jobs as possible on $m$ identical machines. Choices may change at each slot.

Let $V(n,D)$ be the minimum expected time to completion. The maximum possible remaining work $(k+1)n+\sum_{d\in D}d$ decreases at each nonempty slot. Thus one can use backward induction, minimizing one plus the expected successor value. A single choice of minimizer at each state suffices. Write $[j]$ for one known job with $j$ slots left, discarding zeros.

## The comparison

If $0\le j<k$ and $n>j(m-1)$ then

$$
\mathbb E V(n-1,R\uplus[j+1]\uplus[Y])\le V(n,R\uplus[j]).
$$

On the left a fresh job was tested earlier in place of one unit on a marked job. Its outcome is known when making the next decision.

Induct on maximum work on the right. If fewer than $m$ jobs are present there, $j=0$ and all jobs fit on each side. Couple a fresh job of length $1+Y$ on the right with the two lengths $1,Y$ on the left. Running everything in parallel takes no longer on the left.

Otherwise take an optimal first action on the right. Leave the early outcome untouched on the left. Let $r$ be the number of tests on the right.

- If the action serves the marked job, then $r\le m-1$. Copy the action. The new comparison has marked length $j-1$ and $n-r>(j-1)(m-1)$ fresh jobs on the right. Apply induction for each common outcome and average.
- If the action skips the mark and $r>0$, substitute service on the left mark for one test. The early outcome has precisely the law of the omitted test, independently of the other draws. The successor distributions agree after averaging.
- If it skips the mark and makes no tests, copy the action. The same comparison holds with less work on the right.

Each proposed action is feasible before any new test returns. Optimal continuation can use the early observation.

## The threshold

When $n\ge k(m-1)+1$, consider any action serving a known job of length $j+1$ and testing $r$ fresh jobs. Then $r\le m-1$, and

$$
n-r\ge(k-1)(m-1)+1>j(m-1).
$$

Replace that service with one extra test. Conditional on the common tests, the comparison says the expected successor value cannot increase. Repeat until the action starts $m$ fresh jobs. Starting with an optimal action proves optimality with the required cutoff. The [formal proof](verification.md) uses induction on a finite horizon and then proves stability at the work bound.

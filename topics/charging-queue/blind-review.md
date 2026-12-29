# Blind review of the EV charging counterexample

29 December 2026 UTC. Agent-assisted independent review. I read the original claim and anonymous manuscript and reconstructed the calculations before consulting the supplied checker or Lean specification. I had no role in developing the argument. This report assesses the anonymous version and identifies small clarifications for the final manuscript.

## Mathematical judgment

**Pass.** The example disproves Conjecture 1 of Tian Zhang, Wei Chen, Zhu Han and Zhigang Cao, [arXiv:1301.2457v1, 11 January 2013, §IV.D, p. 5](https://arxiv.org/pdf/1301.2457v1#page=5). Under one common budget $7/8$, the two-dimensional control has minimum expected average queue $1$. Every feasible policy with greedy battery allocation has a lower limit of expected average queue length at least $9/8$, and a stationary deterministic policy achieves this value. The separation holds even when the restricted controller can change every service decision and randomize using the observed history. I found no substantive gap.

### Original model and quantifiers

I checked the system on [pp. 2–4](https://arxiv.org/pdf/1301.2457v1#page=2), the reduction (23)–(25) on p. 5, and the adjoining remarks and stability assumption on [p. 6](https://arxiv.org/pdf/1301.2457v1#page=6).

- Take the special case $C=1$ of §III with $M=2$, $\tau=\mathcal E=E_{\max}=1$. One arrival per slot is a one-state ergodic Markov chain. Independent renewable and price chains on $\lbrace 0,1\rbrace$ and $\lbrace 1,3\rbrace$ have each row $(1/2,1/2)$. They are finite, irreducible and aperiodic. The fixed initial state $(1,1,0,0,1)$ fits the expectations conditional on $x$ in (6)–(7). No stationary start is required.
- The decision state in §III includes the current renewable arrival $r$ and price $p$. With integer service $0\le k\le\min(q,2)$ and withdrawal $0\le w\le b$, (1), (4), (5) give $q'=q-k+1$, $b'=\min(1,b-w+r)$ and $c=p\max(k-w,0)$. Thus $r$ is observed when acting but cannot be spent yet. Equations (24)–(25) enforce $w=\min(k,b)$. Both witnesses also respect the practical condition $w\le k$ in (12), and their queues stay bounded by two. This verifies the p. 6 stabilization assumption.
- Equation (23) repeats the cost symbol of (24a). Its right side averages queue length, as does (6). The manuscript interprets it correctly. The conditional expectation notation in the auxiliary discounted recursion (10) could suggest a different arrival index. The explicit state, transition (1) and reduced transition (25) consistently use the current arrival. The conclusion applies to these explicit equations. The large-multiplier observation following (25) is a separate remark, with no such hypothesis in Conjecture 1.
- The comparison uses the limsup of the expected time average in each criterion separately. It applies to causal policies. Even if one interprets the source as allowing only Markov policies, both witnesses belong to that smaller class and the lower bounds still apply.

### Independent verification

By induction $1\le q_t\le t+1$, $b_t\in\lbrace 0,1\rbrace$ and $0\le c_t\le6$. Hence finite-horizon expectations exist, and $1$ is a universal queue lower bound.

For the pair $s=(q,b)$ before observing the draw and greedy actions let $y=q-b$, $g=k-w$ and $z=y-g$. If $k=0$, then $z=q-b$. Otherwise $w=b$ and $z=q-k$. Both give $0\le z\le q'-1$. Storage overflow only increases $y'=q'-b'$ relative to $1+z-r$. For $V=3\min(q,7)-2b$ and $q\le6$, substitution gives

$$
q+c+V(s')-V(s)\ \ge\ 1+2(1-r)+(p-2)y+(3-p)z.
$$

Dropping the nonnegative last term before conditioning leaves a lower bound of $2$ in expectation given the history before the draw. The action may depend on both observed coordinates. For $q\ge7$, the potential drops by at most five, so $q+c+V(s')-V(s)\ge2$ pathwise.

As a separate exact check I enumerated all deterministic maps from the four draws to feasible counts for each $(q,b)$ with $1\le q\le8$. There are $2\cdot2^4+14\cdot3^4=1166$ such maps. The minima of the expected quantity $q+c+V(s')-V(s)$, in increasing order of $q$, were

| Battery | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $0$ | 2 | 2 | 3 | 4 | 5 | 6 | $11/2$ | 7 |
| $1$ | 2 | 2 | 3 | 4 | 5 | 6 | $13/2$ | 8 |

For $q\ge8$ both queue terms in the potential are capped. Increasing $q$ by one increases each entry for a fixed response by one. Conditional randomization gives a convex combination of the deterministic values. The supplied command `python3 check.py` separately passed all 184 local actions and both policy checks.

The initial state and draw are fixed. Write $D_N$ and $G_N$ for the expected average queue and cost in the first $N$ slots. For $N\ge1$, summing the conditional inequalities from $1$ to $N-1$ gives

$$
N(D_N+G_N)\ge 2(N-1)+\mathbb E[q_0+c_0+V(s_1)-V(s_N)].
$$

Since $1\le V\le21$ and $q_0=1$, the right side is at least $2N-21$. This estimate is uniform over histories and horizons. Feasibility gives $G_N\le7/8+\varepsilon$ eventually, hence $D_N\ge9/8-\varepsilon-21/N$ eventually. There is no exchange of limits with expectation, no addition of separate limsups as an equality and no recurrence assumption on competing policies.

I also reconstructed both witness chains from the four draws using rational arithmetic. In either policy slot zero costs one and returns to $(1,0)$. The full policy serves one and uses the battery whenever $p=3$ or $r=1$, retaining the stock otherwise. The states are $(1,0),(1,1)$, with transition rows $(1/2,1/2),(1/4,3/4)$ and expected costs $(2,1/4)$. Their invariant weights $(1/3,2/3)$ give cost $5/6$ and queue $1$. The restricted policy serves as many vehicles as possible except at $(q,b,r,p)=(1,0,1,3)$, when it serves none. Append $(2,1)$ to the state list. The first row is $(1/2,1/4,1/4)$ and both remaining rows are $(1/2,1/2,0)$. Expected costs are $(5/4,0,2)$. The weights $(1/2,3/8,1/8)$ give cost $7/8$ and queue $9/8$. Both finite chains are irreducible with a self-loop. Independently of stationarity I checked the manuscript's conditional cost and queue equalities on every row. Telescoping the bounded potentials proves convergence from the prescribed initial state.

## Readability and attribution judgment

**Pass with minor clarifications.** A graduate reader can follow the argument without Lean. The opening explains why comparing two bills would miss the possibility of rescheduling service. The proof motivates $y$, the mean-price coefficient, the extra queue term and the cutoff seven. The reduced policy table and one worked row make the arithmetic reproducible. There is no need for additional dynamic programming, duality or Markov-chain existence results.

- Make the full stationary rule total by specifying $(k,w)=(0,0)$ when $q=0$. This state is unreachable from the chosen initial state. The extension satisfies the source's definition of a policy on its entire state space.
- Cite §III and (1), (25) together at the observation-timing sentence. Note that both policies satisfy (12) and stabilize the queue. These additions prevent confusion with the discounted recursion.
- The reduced potentials can be motivated in one sentence. Solve the three row equations for each reward up to an additive constant, or observe that their sum is $3q-2b$ on reachable states. This last identity explains why both equalities fit the same lower bound.
- The [journal abstract](https://khu.elsevierpure.com/en/publications/charging-scheduling-of-electric-vehicles-with-local-renewable-ene/) discusses the reduction. The [conference abstract](https://khu.elsevierpure.com/en/publications/electric-vehicle-charging-scheduling-under-local-renewable-energy/) reports greedy allocation for given service counts without specifying the carryover law. I could not confirm the full texts. Keep the conclusion attached to the dated preprint. The citation to [van de Ven et al., Theorem 1](https://arxiv.org/pdf/1203.1891v3#page=3) gives appropriate context for exogenous demand and discounted costs. This review makes no independent priority claim.

## Formal scope judgment

**The specification captures the disproof. Proof verification was outside this review.** After completing the independent calculations I read `EVClaim.lean`. The following points concern what a proof of `EV.Claim` would establish.

- `legal` and `step` use the correct action constraints and updates. Natural subtraction on legal states agrees with ordinary subtraction in the transitions and implements the positive part in `grid`. The initial condition and transition ensure $q\ge1$ and $b\le1$ even though the state type also contains unreachable pairs.
- `Law` requires nonnegative normalized weights on legal support. Finite support covers all feasible randomizations because the action set at each state is finite. `Policy` has the full observed state and prior states, draws and actions. Time is the history length. A policy with private memory can be represented by its conditional action distributions on observed histories, with arbitrary legal extensions on zero-probability histories. Future draws remain independent. Induction on the horizon gives identical finite path probabilities.
- `period`, `future` and `amount` evaluate the expected sum for a single fixed policy. At horizon $n+1$ there is one fixed initial draw followed by $n$ fresh uniform draws. Each distribution is chosen after its draw and before the next one. The model grants no future information.
- `cap` is exactly the eventual upper bound defining a finite limsup cap after clearing the positive horizon. The zero horizon contributes $0\le0$. `optimum` requires one feasible witness and compares its target with every possible finite upper bound of every feasible competitor. Infinite limsup queues cannot improve a finite optimum. `EV.Claim` asserts both constrained optima and their strict inequality. This suffices to refute the exact equivalence.
- The proposition alone does not assert the stronger liminf bound, stationarity of the witnesses or their separate exact cost limits. Give those statements formal credit only if established separately. I did not audit a compiled proof, exported theorem, dependencies or axioms.

### Reviewed versions

SHA-256 of the supplied anonymous files follows.

```
285b535d2134ebc00d6aed3801d51cc05afeb5932db4883b279609029e78932f  anonymous.tex
dfb9298ed3e437fc2aa5fc34783d13f7cd3ab4853fd2da515ce2b397cbf38c18  EVClaim.lean
f9b1318e501dd11f90bf18913413f6be9749a4dd3eac6bf4b435ecfbceb8d1ce  check.py
```

## Coordinator response

All three suggestions were adopted. The full rule specifies the zero action at an empty queue. Section 2 ties the order of events to the decision state and the explicit transitions. Section 5 notes both the energy restriction and bounded queues. Section 4 explains the potentials by adding the two identities. The automated citation check uses the verified Crossref records for the IEEE DOIs. The [source comparison](sources.md) records the other literature checks.

The formal specification is unchanged. The [verification record](verification.md) covers the separate proof and replay phase.

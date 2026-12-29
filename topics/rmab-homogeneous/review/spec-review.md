# Independent specification for the homogeneous rolling LP, issue #830

Agent-assisted source comparison, 29 December 2026 UTC. I read the issue’s stated question and source, without consulting a proposed proof or implementation. This is a specification and literature screen. It gives no verdict on a candidate and makes no priority claim.

## Source and exact guarantee

Nicolas Gast and Dheeraj Narasimha, [Model predictive control is almost optimal for restless bandits](https://proceedings.mlr.press/v291/gast25a.html), COLT 2025, PMLR 291, 2326–2361, [Theorem 1, §4.1, printed paper p. 7, (11)](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=7). The PMLR paper uses local pages 1–36. The copy at the linked PMLR source commit has SHA-256 `cd817dbeec89c68d107dbe816ea7afd940bed16585b05f0120e8bca49b7bd90b`, matching the local PDF. I found no proceedings DOI in the PMLR entry. Use the proceedings link for this version. [arXiv:2410.06307](https://arxiv.org/abs/2410.06307) lists v1 on 8 October 2024 and v2 on 5 June 2025.

Fix a finite nonempty state space $`S`$, two row-stochastic kernels $`P^a`$, rewards $`r^a_i`$ in $`[0,1]`$, and an activation fraction $`\alpha`$ (an interior fraction suffices). The same parameters hold for all arms and populations. For a fixed positive integer $`k`$, write $`P^w=P^{w_1}\cdots P^{w_k}`$ and set

$$
\rho_k=\min_{i,j\in S,\ w\in\lbrace 0,1\rbrace ^k}
\sum_{z\in S}\min\lbrace P^w_{iz},((P^0)^k)_{jz}\rbrace .
$$

Assumption 1 on p. 6 requires $`\rho_k>0`$ for some finite $`k`$. This compares prescribed action sequences with passivity. The product just before (10) repeats $`a_k`$ in the typography. The sequence indices in (10) and the explanation directly after it require the whole word. There is no minimization over feedback maps. Neither ergodicity of the passive matrix, a unichain condition on controlled chains, nor Assumptions 2–3 of §4.2 are additional hypotheses of Theorem 1.

Put $`C=(k/\rho_k)(3+2k\alpha/\rho_k)`$. For every $`\epsilon>0`$, Theorem 1 asserts the existence of a positive finite horizon $`\tau(\epsilon)`$ giving the following bound for Algorithm 1.

$$
V^{(N)}_{\mathrm{LP},\tau(\epsilon)}
\ge V^\infty_{\mathrm{opt}}-2\epsilon-(2C+1)\frac{\alpha N-\lfloor\alpha N\rfloor}{N}- C\sqrt{|S|/N}.
$$

The intended horizon is fixed for the model and tolerance as $`N`$ varies. The printed theorem does not explicitly quantify over $`N`$ or the start. Its explanation invokes the large-population limit and $`V^N_{\mathrm{opt}}\le V^\infty_{\mathrm{opt}}`$ to assert optimality against the feasible benchmark as $`\tau,N`$ grow. Treat (11) as existential in $`\tau`$, without assuming monotonicity of the gain in $`\tau`$. A fixed positive separation for every positive integer $`\tau`$ along one unbounded integral-budget subsequence defeats even horizon selection depending on population and start. A single bad horizon cannot do this.

## Benchmark, start and action law

Sections 2.1–2.3, pp. 3–4, (1)–(6), use a fully observed vector $`s\in S^N`$ and a joint binary action $`a`$ with $`\sum_i a_i\le\lfloor\alpha N\rfloor`$ at every epoch. Its reward is $`R_N(s,a)=N^{-1}\sum_i r^{a_i}_{s_i}`$. Its conditional next-state probability at $`z`$ is $`\prod_i P^{a_i}_{s_i z_i}`$. Independence pertains to these transitions conditional on the joint action. The actions can be dependent. A stationary policy assigns a probability distribution on feasible joint actions to every joint state. Deterministic state-dependent actions are included. The comparison class need not be symmetric or anonymous.

For initial state $`s_N`$ and stationary policy $`\pi`$, define

$$
J_N(\pi,s_N)=\lim_{T\to\infty}\frac1T
\mathbb E^{\pi}_{s_N}\sum_{t=0}^{T-1}R_N(S_t,A_t),
\qquad V^N_{\mathrm{opt}}(s_N)=\max_{\pi\in\Pi^{(N)}}J_N(\pi,s_N).
$$

Algorithm 1 takes the start as an input on p. 6. The statement on p. 4 that conditions will ensure independence of the initial state explains suppressed notation. It does not specify an additional hypothesis. Use the same specified start in both gains and record that choice. A stationary controller alternating cohorts must recover its action from the observed joint state, including a well-defined action on every other state. A time-parity schedule alone is insufficient. The time limit is for each $`N`$ first. The transient reward, even if high, must be included before passing to that limit.

Write $`x_i`$ for the fraction in state $`i`$, $`u_i`$ for the fraction both in state $`i`$ and active. Define

$$
U(x)=\lbrace u:0\le u\le x,\ \sum_i u_i\le\alpha\rbrace ,\qquad
F(x,u)=(x-u)P^0+uP^1,\qquad R(x,u)=(x-u)\cdot r^0+u\cdot r^1.
$$

The static benchmark in (11) is the largest $`R(x,u)`$ with $`x\in\Delta_S`$, $`u\in U(x)`$ and $`F(x,u)=x`$. This follows (4), (5b,c) and the equivalent occupation LP in Appendix F p. 30 with masses $`y(i,0)=x_i-u_i`$ and $`y(i,1)=u_i`$. A literal second unit simplex for $`u`$ in (5a) would make the problem infeasible for $`\alpha<1`$. The benchmark does not constrain reachability from $`s_N`$.

A feasible stationary comparator of gain $`B_N`$ yields $`B_N\le V^N_{\mathrm{opt}}(s_N)`$. For the static inequality it suffices to exhibit a feasible fixed point with objective at least $`B_N`$. Alternatively average the expected empirical occupancies through time $`T-1`$. Their linear balance error is $`(\mathbb E X_T-X_0)/T`$ by (6), which vanishes. A compactness limit gives the matching stationary occupancy. This does not rely on the paper’s additional assertion of asymptotic tightness. A gap solely against an unreachable relaxation does not answer the feasible policy question.

## Which terminal vector counts

Section 3.1 p. 5, (7)–(8), fixes a dual multiplier $`\lambda`$ for the flow equality (5c) of an optimal stationary relaxation. From any observed empirical state, maximize $`\sum_{t<\tau}R(x_t,u_t)+\lambda\cdot x_\tau`$ subject to $`u_t\in U(x_t)`$ and $`x_{t+1}=F(x_t,u_t)`$ at every step. Only $`u_0`$ of an optimal plan is rounded and implemented. Re-solve with the same horizon from each newly observed state.

The last paragraph of §3.1 explicitly claims the proof also works after replacing the terminal vector by zero and describes omitting it in practice. A zero-terminal separation addresses that assertion. For (11) under its stated definition, independently verify zero is an optimal flow multiplier for the instance, or cover an actual optimal multiplier. Appendix F pp. 30–34 supplies this certificate. With gain $`g`$, budget price $`\nu\ge0`$ and normalized vector $`\min_i\lambda_i=0`$, check

$$
g+\nu a+\lambda_i\ge r_i^a+\sum_jP^a_{ij}\lambda_j
\quad(i\in S,\ a\in\lbrace 0,1\rbrace ),\qquad
g+\nu\alpha=R(x^\ast,u^\ast)
$$

for a feasible static point. When $`\lambda=0`$ the two inequalities become $`g\ge r_i^0`$ and $`g+\nu\ge r_i^1`$. A nonzero budget price is allowed. Equivalently, Lemma 6 on p. 23 permits direct proof that $`R(x,u)+\lambda\cdot(F(x,u)-x)`$ over all single-stage feasible pairs is at most the attained stationary value. If possible, also check that some action attains the dual inequality at each state. This meets even the Bellman equality reading of Lemma 12 on p. 31. The dual LP itself imposes inequalities. Minimum-zero normalization fixes additive constants, without guaranteeing uniqueness among distinct optimal vectors. State explicitly if a disproof uses one valid multiplier. It does not then exclude success for a specially selected alternative.

## Rounding and the formal target

Appendix B.1 pp. 18–19 first truncates to a nonnegative $`v\le u`$ with total mass $`\min(\sum_i u_i,\lfloor\alpha N\rfloor/N)`$. It gives state $`i`$ the active count $`\lfloor Nv_i\rfloor+Z_i`$, with Bernoulli mean $`Nv_i-\lfloor Nv_i\rfloor`$ and a cap on the sum of increments equal to the ceiling of the sum of those means. The pseudocode outputs counts. Divide by $`N`$ only when returning to empirical masses. Nonnegativity of $`v`$ is implicit in feasibility. For integral $`\alpha N`$, $`v=u`$ by equality of sums. If every $`Nu_i`$ is integral, all increments vanish almost surely. Allocations within each state may still differ. Dependence between rounded coordinates is allowed. Avoid the sign misprint in Lemma 3 by deriving the integral case directly.

An independent Lean specification should expose the following quantifiers and semantics. They can be specialized to a concrete fixed model and a population sequence such as $`N=2m`$ with $`m>0`$.

1. Verify the stochastic rows, reward ranges, activation fraction, overlap over all initial pairs and words, and fixed optimal normalized balance multiplier. Certify the static value or a sufficient lower bound. Keep the model, $`k`$, a positive overlap bound and the multiplier independent of population and horizon.
2. For each population give a joint start and a feasible stationary comparator with a proved expected-average limit $`B_N`$. For each $`\tau\ge1`$ formalize all optimal first controls of the real-valued problem (8), the allowed count rounding and the resulting joint policies. Include nonemptiness of the implementations being quantified over. An upper bound over a larger class, such as all feasible stationary continuations after a specified first action, requires a proof that every LP implementation belongs to that class.
3. A strong universal stationarity assertion has the form $`\exists\delta>0`$ such that for each sufficiently large population in that sequence, for every $`\tau\ge1`$ and every stationary randomized LP implementation $`\pi`$, one has $`J_N(\pi,s_N)+\delta\le B_N`$. The same $`B_N`$ and comparator work for all horizons and tie choices. If claiming an exact hard optimum, add $`J_N(\sigma,s_N)\le B_N`$ for **every** hard-budget stationary randomized $`\sigma`$, including those with arbitrary actions outside the candidate’s trajectory. This last assertion is stronger than needed for a separation. Conversely, a single benchmark lower bound suffices to refute the approximation. Restricting to deterministic count policies or to invariant initial laws changes the universal claim.
4. One finite formalization uses a stationary joint stochastic matrix of actions $`\pi_s(a)`$ supported on the budget, $`K_\pi(s,z)=\sum_a\pi_s(a)\prod_iP^{a_i}_{s_i z_i}`$, and $`f_\pi(s)=\sum_a\pi_s(a)R_N(s,a)`$. The formal Cesàro means are $`T^{-1}\sum_{t<T}(K_\pi^t f_\pi)(s_N)`$. Prove the gain limits or bound every finite mean by a constant plus an error tending to zero, with explicit limit existence where the conclusion asserts an actual gain. A uniform upper bound on the limsup suffices against a putative lower guarantee. If proving a statement for all invariant laws, separately bridge from the prescribed start using finite-time measures or limit points. An invariant measure need not be the gain law from $`s_N`$.
5. Deduce failure of (11) with some fixed $`\epsilon>0`$ and arbitrarily large integral-budget $`N`$ for which $`2\epsilon+C\sqrt{|S|/N}<\delta`$. If using a lower bound $`0<r\le\rho_k`$ in $`C`$, show it gives a larger error. A proof against this weaker guarantee suffices. The quantifier over all horizons makes both the population-uniform and population-dependent readings fail. Distinguish a formal arithmetic certificate from a proof that checks the stochastic policy comparison itself.

## Bounded provenance screen

On 29 December 2026 UTC I checked the PMLR file history, the arXiv version history, [authors’ repository](https://github.com/ngast/paper_banditMPC_colt2025/tree/a8286fc8e1eed91e259544dfca94a542076a6ab8) and its open and closed issues. The only PMLR main-branch PDF change was the 2 July 2025 volume upload. I found no subsequent correction there. The [ICLR forum](https://openreview.net/forum?id=EUAxxrxOM8) returned a verification challenge and the notes endpoint returned HTTP 403. I could not check review discussions.

- Search queries included the title with “erratum OR corrigendum OR correction OR gap OR counterexample”, “Narasimha LP-update bandits feedback ergodicity failure counterexample coupling condition overlap non-ergodic”, “Gast Narasimha fixed action sequence restless bandits ergodicity assumption proof gap”, “LP-update open-loop restless feedback synchronization gap rolling policy counterexample” and “Gast Narasimha rolling horizon multichain LP-update counterexample average reward synchronization”.
- GitHub issue queries for “Model predictive control” + “restless bandits” + “counterexample” and “2410.06307” + “ergodicity” excluded this repository. I also searched repositories for “restless bandit rolling horizon” and code for “Narasimha” + “restless bandits” + “counterexample” and “Narasimha” + “open-loop” + “synchronization” + “restless”. A further code query combining “rolling”, “feedback”, “LP-update” and “synchronization” returned HTTP 503. [Issue #830](https://github.com/ProgramComputer/open-math-research/issues/830) separately records the direct X search by the project lead. I did not repeat that browser search.
- [EDGE-Public, Synchronization, relaxation gaps, and uniform planning horizons in heterogeneous restless bandits](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md), dated 25 November 2026 and published on GitHub 26 November, distinguishes prescribed words from feedback. Its §1, §5 and Part I.F expressly distinguish the heterogeneous relaxation obstruction and the absence of a policy-versus-optimum lower bound. Credit this earlier work. Its negative population prefixes have differing arms.
- [Hong, Xie, Chen and Wang, arXiv:2405.17882v3, EC.5.1, printed ec11](https://arxiv.org/pdf/2405.17882v3#page=53) has two constant relaxation gaps. Its two-state identity and deterministic swap examples both have disjoint passive rows for every word length, violating (10). Its refreshed example gives a vanishing gap. [Hong et al., arXiv:2609.38132, §I.C](https://arxiv.org/pdf/2609.38132#page=2) describes the homogeneous bound as related work.
- [Narasimha and Gast, arXiv:2511.08097v2, pp. 13–14](https://arxiv.org/pdf/2511.08097v2#page=13) treats heterogeneous arms. Its feasible comparison in Corollary 7, (17), assumes Conjecture 1. A failed premise cannot by itself disprove that conditional implication.

This bounded screen located no earlier disproof of the same-start, fixed homogeneous policy comparison. It does not establish novelty.

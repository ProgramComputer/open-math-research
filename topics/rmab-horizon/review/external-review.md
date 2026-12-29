# Independent review of the EDGE-Public disproof for issue #824

**Verdict, 29 December 2026 UTC.** The earlier manuscript disproves Conjecture 1 for the horizon of (15) under the published fixed-action-word assumption. It also disproves the corresponding uniform residual criterion in (28). Its all-policy bound implies that Theorem 9, (21), fails too. This last application is an inference of this review. The earlier manuscript explicitly applies its argument to (15). I found no substantive gap in the negative results reviewed here.

This was an independent agent-assisted mathematical check. I reconstructed the proof from the two sources and made additional exact arithmetic checks. I did not audit the manuscript’s positive results or its reported numerical experiments. No Lean or Rocq proof for this manuscript was supplied. The review establishes neither a feasible-policy separation for issue #830 nor a claim about the conditional implication (17).

## Provenance

- Dheeraj Narasimha and Nicolas Gast, [Model Predictive Control is almost Optimal for Heterogeneous Restless Multi-armed Bandits](https://doi.org/10.48550/arXiv.2511.08097), [v2, 1 September 2026](https://arxiv.org/abs/2511.08097v2), [Conjecture 1, §4.1, printed p. 14](https://arxiv.org/pdf/2511.08097v2#page=14). The authors distinguish population-dependent horizons in Remark 4 and list the conjecture as open on p. 30.
- [EDGE-Public, *Synchronization, relaxation gaps, and uniform planning horizons in heterogeneous restless bandits*](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md), manuscript dated 25 November 2026, [commit e0d6e46](https://github.com/LUOLINGc325/EDGE-Public/commit/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f) dated 26 November 2026 UTC, blob `36d21a37872e6532994945b609275a7d1577ec8d`. The argument is in overview §§1–5 and Parts I–III, especially Part III, Theorems 4.1 and 6.2. The [repository](https://github.com/LUOLINGc325/EDGE-Public/tree/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f) describes a collaborative multi-model research system. I found no personal byline in the manuscript. Credit EDGE-Public with its repository identifier and commit. Git committer metadata alone does not establish authorship.
- I checked the [topic files](https://github.com/LUOLINGc325/EDGE-Public/tree/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon). They contain a README, the manuscript and a plot. The text used here matches the December 28 snapshot at `31ec557648be74e08b66dc5161cf6b9b536c6875` byte-for-byte. The manuscript SHA-256 is `5ae614190e36e4eb04eec51cfbb53bcc60cada85d3d47e254c1d52c303523ac6`. The local copy of the original v2 PDF has SHA-256 `dca21923b8854e6364f67b0358837b6a30ec6e66bb9743b61506a13edc842c06`.

## Scope of the source claim

Narasimha and Gast, pp. 6–12, (1)–(13), allow finite and distinct state spaces, rewards in $`[0,1]`$, two actions and at most $`\alpha N`$ activations in each period, with $`0<\alpha\le1`$. Conditional on the observed current state and joint action, the next states have the product transition law. The criterion is expected time-average reward per arm from a given initial state. The feasible optimum in (3) uses stationary randomized policies. The static benchmark $`g^*`$ in (4)–(6) maximizes mean reward over separate stationary arm occupancies with a shared **average** activation constraint. The finite-horizon plan in (7)–(10) has a budget on expected activations at every time and a terminal value paired with a fixed optimal balance multiplier. Algorithm 1 uses the first action after rounding. Appendix H, pp. 53–54, requires pathwise feasibility.

In [(14) and Assumption 1, pp. 12–13](https://arxiv.org/pdf/2511.08097v2#page=12), compare an arm’s row after any prescribed length-$`k`$ action word with the same arm’s passive $`k`$-step row from any other or identical initial state. Minimize the sum of coordinatewise minima over all words, start pairs and arms. This tests predetermined words. A feedback policy that chooses its second action after seeing the intermediate state is outside that minimum. There is no bound on controlled mixing times and no fixed bound on the number of arm types.

For each tolerance $`\epsilon>0`$, Conjecture 1 asks for one horizon using only $`\epsilon`$, $`\max_n |S^{(n)}|`$, $`\alpha`$, $`k`$ and $`\rho_k`$ in Theorem 5. The horizon cannot vary with the population or the remaining model data. A persistent gap against every feasible policy in one sequence with all those parameters fixed and a bounded permitted multiplier suffices to refute it. A large deterministic planning residual by itself would show only that the criterion used in the proof cannot be uniformly attained.

## Reconstruction of the instance

Use $`4\mid N`$, $`N\ge4`$, $`b=N/4`$, $`M=N-1`$, $`\alpha=1/4`$. One two-state arm has zero reward, identical passive rows $`(1/4,3/4)`$ and identical active rows $`(3/4,1/4)`$. Call it the anchor. For each of the other arms $`1\le n\le M`$, let $`t=t_n\in(0,1/8]`$ and define

$$
q(d)=(d/2,d/2,1-d),\qquad D=1+t-t^2,\qquad R=\frac{1+2t}{2D}.
$$

In states 1, 2, 3 the passive rows are $`q(1-t^2),q(t^2),q(t)`$. Interchange the first two rows to obtain the active kernel. Reward $`R`$ is earned only at $`(1,0)`$ and $`(2,1)`$. Each kernel has strictly positive entries. The inequalities $`1+2t>D`$ and $`2D>1+2t`$ give $`1/2<R<1`$. Thus every finite joint chain under a stationary policy has strictly positive one-step transition probabilities. Every initial state is allowed.

Call states 1 and 2 good. From a row $`q(d)`$ either prescribed next action gives good probability $`f(d)=t+(1/2-t)d`$. This affine map is increasing. Its extremal inputs $`t^2`$ and $`1-t^2`$ both occur in the passive comparison. The overlap between $`q(d)`$ and $`q(e)`$ is $`1-|d-e|`$. Thus a main arm’s exact two-step minimum is

$$
1-(1/2-t)(1-2t^2)=1/2+t+t^2-2t^3>1/2.
$$

The last action alone fixes the anchor’s row, so its minimum is $`1/2`$. The population has exactly $`k=2`$, $`\rho_2=1/2`$ as a valid witness pair and maximum state count three. No lower-bound substitution for $`\rho_2`$ is involved. For comparison, a feedback controller can choose the matching action in each good state, yielding good probability $`t+(1-t^2-t)(1-t^2)`$ from the best first-step row. Its overlap with the worst passive row tends to zero with $`t`$. This verifies the distinction used in Part I.F.

## Static LP and the multiplier

Write $`\beta=b/M\le1/3`$, $`z=[t+(1-2t^2)\beta]/(1/2+t)`$. Put mass $`z/2,z/2-\beta,\beta,1-z`$ on $`(1,0),(2,0),(2,1),(3,0)`$ respectively. It sums to one. The smaller good-state passive mass is $`t[1-2\beta(1+t)]/(1+2t)>0`$, and $`1-z=[1-2\beta(1-2t^2)]/(1+2t)>0`$. The next good mass is $`t+(1/2-t)z+(1-2t^2)\beta=z`$. The next row is symmetric on the two good labels, giving full flow balance. The anchor’s passive stationary distribution completes feasibility at total activation $`M\beta=b`$.

Use budget price one, anchor gain and potential zero, main gain $`\gamma=t/(2D)`$ and potential $`\mu=(1,0,c)`$ with $`c=(t-t^2)/(2D)`$. In the source’s normalized pairing, a row has slack $`\gamma+a+\mu(i)-P^a_i\mu-r(i,a)`$. Since $`q(d)\mu=c+d/(2D)`$, the main slack pairs for actions $`(0,1)`$ are $`(0,2),(0,0),(0,1)`$ in the three states. The anchor slacks are $`(0,1)`$. All occupied pairs are tight. Averaging the inequalities over stationary occupancies cancels the potential, proves the upper bound, and gives equality at the displayed feasible point. Thus

$$
g_N^*=\frac14+\frac1N\sum_{n=1}^M\gamma_n.
$$

For uniqueness up to shifts, any optimal dual is tight on this same support. Subtract each main potential’s third entry and denote the mean of its first two by $`d`$. The state-3 and state-2 passive equalities give gain $`td`$ and second entry $`(t^2-t)d`$. The state-1 passive equality then gives $`(1+2t)d=R`$. Active state 2 and passive state 1 share row and reward, forcing budget price $`2Dd=1`$. The anchor’s passive equalities force constant potential and zero gain. This checks Part I.B including Lemma B.1.

**Convention to preserve.** EDGE sets each arm’s minimum potential to zero. The source’s footnote 1 on p. 9 sets only the global minimum to zero and Definition 1 permits any particular solution. EDGE’s choice is permitted and has $`\|\mu\|_\infty=1`$ for every population. Claiming this norm for every globally normalized representative would overstate uniqueness, since per-arm additive constants need not all vanish. Such shifts leave the residual and argmax unchanged. The source’s normalized pairing on p. 8 and in (7) is the convention for the displayed potentials. A solver’s raw dual on unscaled balance equations with the objective averaged over arms may instead include a factor $`1/N`$. This would still be bounded. The contradiction uses the exhibited permissible potential and requires no appeal to Lemma 6.

## Stochastic proof and both population constructions

For a fixed subset $`A`$ of main arms, let $`K_h,J_h,L_h`$ count good arms, state-2 arms and wrong actions on good arms respectively. Let $`e_h`$ count active state-2 arms minus active state-1 arms in this subset. Pathwise $`e_h=J_h-L_h`$ and $`L_h\ge(J_h-b)_+`$. Given the history through the previous actions and the new good set at $`h\ge1`$, the good labels are independent fair coins. Indeed, each product-law factor for a specified good label is exactly half its good probability. The labels are sampled before the current actions. Conditioning on those actions would invalidate the binomial step.

For $`K_h=k>b`$, designate $`b`$ good labels before revealing their values. With probability $`2^{-b}`$ they are all 2. The remaining labels still contribute expected excess $`(k-b)/2`$ on that event. Thus $`\mathbb E L_h\ge 2^{-(b+1)}\mathbb E(K_h-b)_+`$ and

$$
\mathbb E e_h=\tfrac12\mathbb E K_h-\mathbb E L_h
\le b/2+(2^b-1)\mathbb E L_h.
$$

Write $`B_A=\sum_{n\in A}t_n`$ and $`a_A=1-\max_{n\in A}t_n^2\ge63/64`$ for nonempty $`A`$. Given the current actions a wrong good arm exits with probability at least $`a_A`$. Other exits can only decrease $`K`$. The total expected entries are at most $`B_A`$. Summing the resulting drift gives

$$
T^{-1}\sum_{h<T}\mathbb E L_h\le B_A/a_A+|A|/(Ta_A).
$$

For the full main set write $`e_h^{\mathrm{all}}`$. Summing the dual slacks and unused budget gives the exact stage identity

$$
g_N^*-R_h+U_h-\mathbb E[U_{h+1}\mid\text{history through current actions}]
=1/4-e_h^{\mathrm{all}}/N,
$$

where $`R_h`$ is mean reward and $`U_h`$ the mean current potential. The anchor’s activity cancels. The sign of the telescoping endpoint in the reward formula is $`(\mathbb E U_0-\mathbb E U_T)/T`$, bounded in absolute value by $`1/T`$. Exclude $`L`$ main arms from $`A`$. Their expected contribution to $`e_h^{\mathrm{all}}`$ is at most $`L/2`$ for $`h\ge1`$, while $`e_0^{\mathrm{all}}\le b`$ from an arbitrary start. These estimates give the lower bound on the gap to any policy’s limsup expected average,

$$
g_N^*-\limsup_{T\to\infty}\mathbb E\frac1T\sum_{h<T}R_h
\ge \frac18-\frac{L}{2N}-\frac{(2^b-1)B_A}{Na_A}.
$$

Before the limit subtract at most $`[1+b/N+(2^b-1)|A|/(Na_A)]/T`$ on the right. This verifies Part III (S5)–(S15). The limit is taken at fixed $`N`$ before varying $`N`$. The argument includes arbitrary randomized nonanticipating policies, so the stationary benchmark in (3), every legal rounding, and the segmented policy are covered.

- In (S16) use $`t_{n,N}=2^{-(b+9)}(1+n/N)`$ with no exclusions. The final error is at most $`2^{-8}(64/63)=1/252`$. The gap is at least $`61/504>3/25`$ at every indicated $`N`$.
- For the single fixed sequence in (S18), use $`t_n=2^{-(n+2)^2}`$, exclude the first $`L=\lceil\sqrt b\rceil`$ and take the anchor with the first $`N-1`$ main arms. The ratio of successive parameters is at most $`1/2`$. Consequently $`\sum_n t_n\le1/256`$, $`B_A\le 2^{1-(L+3)^2}`$ and $`(2^b-1)B_A/a_A\le1/252`$ since $`L^2\ge b`$. The gap is at least $`1/8-L/(2N)-1/(252N)`$. Also $`1/4\le g_N^*\le1/4+1/(512N)`$.
- Protect any $`b`$ main arms by activating just the protected arms in state 2. This is a feasible stationary deterministic controller. Each protected arm’s good probability evolves as $`z'=t+(1-t-t^2)z`$, so its limiting reward is $`R/(1+t)=1/2+t^3/[2D(1+t)]>1/2`$. Other rewards are nonnegative. The feasible optimum is at least $`1/8`$. The upper bound just proved forces its limit to be $`1/8`$ along $`4\mid N`$, uniformly in the initial state. This checks Theorem 6.2 for both the external policy class and the source’s stationary optimum.

## The deterministic residual

I separately checked Parts I.C–F and II because this is an alternative interpretation of the requested uniform horizon. With each main arm initially bad write its fluid state as $`q(z_n)`$ and let $`e_n`$ now be active mass in state 2 minus active mass in state 1. The good-mass recursion is $`z'_n=t_n+(1/2-t_n)z_n+(1-2t_n^2)e_n`$. The rotated stage cost is $`1/4-\sum_n e_n/N`$ by the same slack calculation. The bound $`e_n\le z_n/2`$ gives an increasing free trajectory from zero with value

$$
z^{\mathrm{free}}_{n,h}=\frac{1-(1-t_n-t_n^2)^h}{1+t_n}.
$$

No feasible plan can exceed it coordinatewise. Use all state-2 mass until capacity binds, then split the full budget arbitrarily across available state-2 mass. The threshold $`\sum z_n\ge N/2`$ is eventually reached since the limiting free sum is at least $`8(N-1)/9>N/2`$. Once reached it persists. Indeed $`z_n\le1/(1+t_n)`$ gives $`t_n(1-z_n)\ge t_n^2z_n\ge2t_n^2 e_n`$, so the new good sum is at least half the current sum plus $`N/4`$. The same policy therefore attains the pointwise cost lower bound at every time, proving

$$
C_{H+1}(x_0)-C_H(x_0)=\left(1/4-\frac1{2N}\sum_n z^{\mathrm{free}}_{n,H}\right)_+.
$$

The anchor’s start can be either pure state instead of its passive distribution, since its reward and potential vanish and it can remain passive. This resolves the possible distinction between a general fluid start and a one-hot start in Algorithm 1. For the geometric sequence $`t_n=2^{-(n+2)}`$, the sum is at most $`H/4`$ for fixed $`H`$. The residual tends to $`1/4`$ with $`N`$ yet eventually equals zero at each fixed $`N`$. For $`N=4q`$ discarding $`q-1`$ leading terms leaves a tail at most $`H2^{-(q+1)}`$, proving (D2). Dividing the parameters by a prescribed nondecreasing $`F(4n)\ge1`$ gives the same bound through $`H\le F(N)`$ as in (E1).

For $`H\ge4`$, splitting at $`L=\lfloor\log_2 H\rfloor-2`$ gives the upper estimate $`\sum_n z^{\mathrm{free}}_{n,H}\le\min(M,L+2)`$. The deficit through $`\min(M,L)`$ is at most $`1/4+\sum_{j\ge0}\exp(-2^j)\le5/4`$. With $`q'=1/2-2\epsilon`$ this brackets the first residual horizon between $`2^{q'N}`$ and $`2^{\lceil q'N\rceil+4}`$ for $`0\le\epsilon<1/4`$, $`N\ge8`$, $`q'N\ge2`$. This verifies Part II’s threshold estimates. The residual and stochastic results use different sequences. The former alone would leave policy performance open.

## Application to the exact published bounds

With $`k/\rho_k=4`$, the factor $`(1+k/\rho_k)k/\rho_k`$ equals 20. The exhibited multiplier has norm one. The budget is integral, removing the rounding correction in both bounds.

- [Theorem 5, (15), p. 13](https://arxiv.org/pdf/2511.08097v2#page=13) would give a gap at most $`\epsilon+11\tau(\epsilon)\sqrt{\pi/N}`$. Under Conjecture 1 take $`\epsilon=1/16`$. A fixed $`\tau`$ makes this tend to $`1/16`$, while the best feasible gap tends to $`1/8`$. This verifies the explicit conclusion in the earlier manuscript’s overview §5. It leaves the bare instance-dependent version of Theorem 5 untouched.
- [Theorem 9, (21), p. 18](https://arxiv.org/pdf/2511.08097v2#page=18) gives $`B=20+2=22`$. The same tolerance makes $`B/\epsilon=352`$ an integer, so no rounding of the segment length is involved. The claimed gap is at most $`1/16+7744\sqrt{\pi/N}`$, again impossible. This follows directly from the checked all-policy theorem even though EDGE’s application discusses (15). A countdown followed by a reset is an admissible nonanticipating controller. A fixed phase-dependent rule also admits an expected Cesàro limit by including its finite phase in the state.
- [Corollary 7, (17), p. 14](https://arxiv.org/pdf/2511.08097v2#page=14) assumes the failed conjecture and compares two feasible policies’ values. The lower bound concerns the stationary relaxation. It supplies no positive lower bound on the loss of MPC relative to a feasible optimum. Nor does it give a single fixed homogeneous model for issue #830.

## Earlier related examples and verification limits

Yige Hong, Qiaomin Xie, Yudong Chen and Weina Wang’s [arXiv:2405.17882v3, EC.5.1, ec11](https://arxiv.org/pdf/2405.17882v3#page=53) already gives all-policy constant gaps to the relaxation for a frozen pair of states and for a deterministic flip. The paper credits the flip to their earlier [*Unichain and Aperiodicity Are Sufficient for Asymptotic Optimality of Average-Reward Restless Bandits*](https://doi.org/10.1287/moor.2024.0678), [v1, 8 February 2024, Appendix C p. 23](https://arxiv.org/pdf/2402.05689v1#page=23), [v4, Appendix B.2 p. 38](https://arxiv.org/pdf/2402.05689v4#page=38). Both constant-gap examples have disjoint passive endpoints from distinct starts for every $`k`$. The independent fair refresh example in EC.5.1 has a vanishing gap. Credit the predecessors for the distinction and examples, and EDGE-Public for the earlier resolution with strictly positive kernels and fixed positive word overlap.

[Xiangcheng Zhang, Yige Hong and Weina Wang, NeurIPS 2025](https://doi.org/10.52202/085713-3045), §4, Assumption 1, p. 8, require uniformly bounded mixing times under the chosen optimal single-arm policies. In the displayed stationary certificate a main arm has stationary good mass approaching $`1/2`$ as its parameter vanishes and $`N`$ grows, while from state 3 its good probability after any fixed number $`h`$ of steps is at most $`ht`$. Thus strict positivity here does not supply their uniform bound for that certificate. [Brown and Zhang’s earlier fluid reoptimization paper](https://doi.org/10.1287/opre.2022.0601) is relevant positive background. I checked its abstract only and found no earlier overlap counterexample there.

As a separate diagnostic I used exact Python fractions for $`t=2^{-j}`$, $`3\le j\le20`$, and $`7/57,3/59`$, and $`N=4,8,\ldots,68`$. I checked stochasticity, all two-step products against all passive rows, the six slacks, stationary flow and primal value for these 340 parameter pairs. I verified the integer form of (S7) for all $`0\le b\le k\le64`$ (2,145 pairs). All passed. The proof above supplies the unrestricted argument. I did not reproduce the authors’ 9,390 numerical checks, which are unnecessary for this verdict. This review covers the stated mathematical argument and carries no proof-assistant verification claim.

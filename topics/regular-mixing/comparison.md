# Independent statement review of the regular schedule

The original report below concerns the two formulations of uniform finite bounds. The [release update](#release-update-on-the-limit-argument) records the later specification and proof of convergence and liminf optimality.

Agent-assisted review, 30 December 2026. I checked the statement and its relation to the model. I did not run Lean, inspect an exported proof, or review the proof of optimality.

**Finding.** `Mixing.Claim` has the requested scope for the regular schedule. It gives one zero-phase word, one density and one gain, simultaneously for all initial distributions. It gives no stationary threshold policy. The latter is a separate assertion in the review question.

## Source and scope

I used Dinard van der Laan, [*On the optimality of regularity in mixing Markovian decision rules for MDP control*](https://papers.tinbergen.nl/10036.pdf#page=3), Tinbergen Institute Discussion Paper 2010-036/4, 23 March 2010. All pages below use the printed numbering.

- [Sections 2.1–2.2, pp. 5–6, (1)](https://papers.tinbergen.nl/10036.pdf#page=7) fix time-independent dynamics and immediate expected rewards. A word prescribes which of two allowed deterministic Markov decision rules is used at each epoch. The selection of the rule is fixed in advance. Within a chosen rule the primitive action may depend on the physical state. The matrices and reward vectors already incorporate that dependence. [Section 2.3, p. 8](https://papers.tinbergen.nl/10036.pdf#page=10) also realizes arbitrary input pairs by two primitive actions available in both states.
- [Section 5, p. 17, (9)](https://papers.tinbergen.nl/10036.pdf#page=19) uses the probability distribution as the observed state. Choosing a rule gives the distribution's inner product with its reward vector and then updates the distribution by right multiplication. [Equation (16), p. 20](https://papers.tinbergen.nl/10036.pdf#page=22) takes the supremum over policies. The four real rewards are automatically bounded. The [nonnegative normalization on p. 19](https://papers.tinbergen.nl/10036.pdf#page=21) is harmless because adding a common constant to every reward adds that constant to the gain.
- [Theorem 23, p. 23](https://papers.tinbergen.nl/10036.pdf#page=25) already applies with product length one. The two-state Dobrushin coefficient is the absolute difference between the two first-column entries. [Theorem 25, p. 26](https://papers.tinbergen.nl/10036.pdf#page=28) already gives a special class of optimal words when a coefficient vanishes. Its symbol 1 denotes the first rule, as in [(34), p. 36](https://papers.tinbergen.nl/10036.pdf#page=38).
- [Definitions 26–27, pp. 27–28, (26)](https://papers.tinbergen.nl/10036.pdf#page=29) impose strict discrepancy below one on every contiguous block. [Equation (28), p. 29](https://papers.tinbergen.nl/10036.pdf#page=31) gives the floor formula with arbitrary phase. The target fixes phase zero and indexes the first decision by zero. Equation (29) uses ceilings.
- [Theorem 33, pp. 33–35](https://papers.tinbergen.nl/10036.pdf#page=35) obtains eventual regularity of a threshold iteration under monotonicity and a composition inequality. [Definition 35 and Condition 36, p. 35](https://papers.tinbergen.nl/10036.pdf#page=37) specify and assume availability of an optimal stationary deterministic threshold policy. With the parameters of (35), [Theorem 38, pp. 37–39](https://papers.tinbergen.nl/10036.pdf#page=39) requires $1 \le a+b < 2$ and $1 \le c+d < 2$, so both slopes are nonnegative. Its regularity conclusion also uses the indicated ordering of compositions of the two affine maps. [Section 7.1, pp. 40–41](https://papers.tinbergen.nl/10036.pdf#page=42) discusses relaxing sufficient conditions. The uniform assertion checked here is a proposed extension to both signs without assuming threshold existence. The paper does not state this exact extension as a conjecture.

## Independent formulation and comparison

I wrote [IndependentRegular.lean](lean/IndependentRegular.lean) before reading the proposed Lean files. The proof direction in [CompareRegular.lean](lean/CompareRegular.lean) is `IndependentRegular.asSpecified : Mixing.Claim → IndependentRegular.Claim`. It uses the elementary counting facts in `Counting.lean`. The following mathematical comparison works in both directions.

**Stochastic data.** For the rule, row and column indices, `true` means 1 and `false` means 2. For a rule $j$ write $u=P_j(1,1)$ and $v=P_j(2,1)$. Stochasticity is equivalent to $u,v\in[0,1]$ and second column $(1-u,1-v)^{\mathsf T}$. Thus keeping $u,v$ loses no data. The reward components in `pack` are unchanged. The remaining hypothesis on each rule is $|u-v|<1$. It allows zero, either sign, and absorbing rows. The identity and the deterministic swap are the excluded endpoints.

**Expected reward.** At epoch $k+1$ of the paper the current law is $(p_k,1-p_k)$, with $p_0=p$. For the chosen rule $j=w(k)$ the next first coordinate is $p_k u+(1-p_k)v$. This convex combination remains a probability. The reward at this epoch is $p_k r_j(1)+(1-p_k)r_j(2)$, computed before the update. Induction on $k$ gives identical laws in both files. Linearity of expectation gives the displayed finite sum in `IndependentRegular.total`, with the same $n$ terms as `Mixing.total`. This is the expectation in (1) after summing out the physical state.

**One density.** `Mixing.Regular` and `Mixing.Mechanical` quantify their densities separately. We can use one density for both conditions. Take the mechanical witness $\theta$. Every floor argument is nonnegative, so natural and integer floors agree. Successive arguments differ by $\theta\in[0,1]$. Hence adjacent floors differ by zero or one, exactly the indicator that the floor increased. The block beginning at offset $i$ with length $m$ contains

$$
\lfloor(i+m)\theta\rfloor-\lfloor i\theta\rfloor
$$

ones, by telescoping. Its discrepancy from $m\theta$ is the difference of fractional parts $\lbrace i\theta\rbrace -\lbrace (i+m)\theta\rbrace$, strictly between $-1$ and $1$. This includes $m=0$ and both constant words. Conversely, the integer formula decides every letter of `Mixing.mech`, and recursive counting agrees with the block sum by induction on $m$. Taking $i=0$ and letting $m$ increase proves uniqueness of the density.

**Uniformity.** After the system is fixed, $w,\theta,g$ precede $\varepsilon$. The allowance $B$ may depend on the system and $\varepsilon$ and is independent of the initial probability $p$, the horizon $n$ and the competing word $v$. The case $n=0$ forces $B\ge0$. Every finite competing prefix extends to an infinite word. In particular $v=w$ supplies the upper bound for the selected schedule. For $n>0$, writing $R_n$ for total expected reward, the two estimates yield

$$
\left|R_n(w,p)/n-g\right|\le\varepsilon+B/n,
\qquad
R_n(v,p)/n\le g+\varepsilon+B/n.
$$

First let $n$ tend to infinity and then let $\varepsilon$ decrease to zero. The selected expected averages converge uniformly in $p$ to $g$. All competing expected averages have upper limit at most $g$, even when the competing word changes with the horizon.

**Boundary of the formal claim.** For the distribution-state model of (9), conditional on any realized sequence of choices the state follows the same deterministic recursion. The bound holds on every finite action path, so taking expectations proves the upper bound for randomized history-dependent distribution-state policies as well. This argument also identifies the value in (16) since the selected word is admissible. It uses no equality between the average of an individual random path and the performance of a randomized policy. The Lean statements compared here contain deterministic totals and inequalities. The limit argument, the interpretation by expectations, and the extension to randomized policies above are mathematical deductions outside those statements. Neither statement constructs a stationary deterministic threshold policy or permits switching rules after observing the actual physical state.

## Independence record

The original source file had SHA-256 `eed3a4272cb3b24451889b5ae345247499a2ec9fdf7647fc35711df9dd7f6395`. I changed only its imports to match the available Mathlib modules. The complete body after the imports had SHA-256 `0bd28ed4e3640620fc580c23e24792763a44b1b8077d8d0cb2c5aa33fb6127b5` both times.

| File compared | SHA-256 |
|---|---|
| TI 2010-036/4 PDF | `862f2ca37acac446471f9ce0ecad587512ce5cd97b2c764efce25bb45283dcb2` |
| `IndependentRegular.lean` after import adjustment | `e92f2ded08216a040cf16e2b197da0fb766125e938f77cc19ea4946146123c63` |
| `RegularClaim.lean` | `904cf25a3ce47c7462566ea4fa66338fad3672ad76679c35bd8190bc28870df8` |
| `Counting.lean` | `7d8199de18ef314f2704ae5f25496bbb713da589a167e3021d62dd87ae8cbe8c` |

## Release update on the limit argument

The coordinator retained the two original statements and their [bridge](lean/CompareRegular.lean). The independent specification reviewer supplied [AverageClaim.lean](lean/AverageClaim.lean) before the proof of the limit assertion. Its SHA-256 is `9357a57dd85b28b7282c02a8e38c0928fc9f71bb703587ab2a49490088d6c2db`.

[AverageControl.resolution](lean/Resolution.lean) now takes the word, density and gain from [IndependentRegular.resolution](lean/UniformOptimum.lean) and proves convergence and optimality for the limit inferior. The proof uses the same law and deterministic totals as the first specification. [The second formal review](blind-review.md#second-formal-addendum-on-convergence-and-the-liminf-objective) checked these extra conclusions. The expectation over randomized policies and the threshold construction remain separate written arguments.

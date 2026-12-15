# Blind review of the uniform noise gain question

**Verdict.** The [proof](proof.md) and [counterexample](boundary.md) together settle the question with a necessary distinction about the prediction domain. The original optimizer has a uniform gain for all sufficiently large horizons when every solve starts in $\mathbb X$. If it runs at arbitrary ambient observer estimates with the hypotheses imposed on the sets stated in the paper, those hypotheses alone do **not** guarantee a uniform gain. I found no mathematical gap in either argument.

I conducted this agent-assisted blind review from the anonymized arguments, the Lean sources and Köhler, Müller and Allgöwer, *Constrained nonlinear output regulation using model predictive control*, [arXiv:2005.12413v3](https://arxiv.org/pdf/2005.12413v3), 1 June 2021. I checked the source statements and proof logic. I did not rerun the build or kernel checks.

## Which states are allowed?

* [Section II-A, p. 2](https://arxiv.org/pdf/2005.12413v3#page=2) requires the regulator equations on $\mathbb W$. [Section II-B, p. 3](https://arxiv.org/pdf/2005.12413v3#page=3) defines $\mathbb X=\mathbb R^{n_p}\times\mathbb W$. Assumption 13 frees the plant state. It leaves the true signal in its compact invariant set.
* [Appendix B, p. 20](https://arxiv.org/pdf/2005.12413v3#page=20) defines the storage in (35) on $\mathbb W\times\mathbb W$. Yet (36) uses an estimate in $\mathbb R^n$, and (38) initializes prediction at that estimate. Neither (37) nor (38) requires the estimated signal to stay in $\mathbb W$. With maps defined only on their original domains, an out-of-domain solve may be undefined.
* The ambient assertion in Lemma 2, (39), would require more. In the example, two predictions starting at signals $0$ and $d\gt 0$ separate by $2^j d$ at step $j$ under identical controls. Applying (35) to that pair would exceed its domain. Equation (39) is a claimed consequence, absent from the hypotheses of [Theorem 3, p. 21](https://arxiv.org/pdf/2005.12413v3#page=21).

Thus [Remark 12, p. 22](https://arxiv.org/pdf/2005.12413v3#page=22) needs the domain qualification above. Projecting only the estimate supplied to the optimization gives a separate controller. Its bound requires (37a,b) along the resulting run.

## Independent reconstruction of the obstruction

For the given intervals, $s(w)=w$ and $c(w)=w$ on $\mathbb W$. With $p=w$ and $u=w/2$ the next plant state is $w$, the output is zero, and $u$ is strictly interior. Absolute distance realizes (35). The plant difference halves under the same input. With different inputs its next square is at most $(p-q)^2/2+2(u-v)^2$, sufficient for [Assumption 5, p. 5](https://arxiv.org/pdf/2005.12413v3#page=5). The global slopes of $s$ and $c$ are bounded by two and one respectively. The other Lipschitz tests follow from the affine maps and the reverse triangle inequality.

Writing $a=p-\hat p$ and $b=w-\hat w$, I obtain $a^+=a/2$ and $b^+=(|w|-|\hat w|)/2+3(a+\eta)/2$ directly from (36). Hence $(b^+)^2\le b^2/2+9a^2+9\eta^2$. This gives (37b) for $E=36a^2+b^2$ with contraction $1/2$. The squared correction is $9(a-b+\eta)^2/4\le 27(E+\eta^2)/4$, and (37a) holds with constants one and 36. These checks allow arbitrary estimates.

For $N=n+1\ge 2$ the zero plan at the origin forces first input zero by nonnegativity. The single measurement error $-2/n$ gives the next estimate $(0,d)$ with $d=3/n$. I checked saturation by summing directly. Raising the first action from $v$ to one increases the immediate cost by at most $2(1-v)$. At tail index $k=0,\ldots,n-1$ the two plant predictions differ by $2^{-k}(1-v)$, both are at most two, and the common signal is $2^{k+1}d$. Thus the tail cost change is bounded above by

$$
(1-v)\sum_{k=0}^{n-1}(4\cdot 2^{-k}-4d)\le (1-v)(8-4nd)=-4(1-v).
$$

Every minimizer therefore starts with one at this solve. The true residual at time two is one. The initial term vanishes, so the coefficient of the noise energy $\sum_{t=0}^2|\eta_t|^2$ must be at least $n^2/4$, even allowing any horizon-dependent initial coefficient. The example fixes the entire system and observer before choosing $N$. Only the test noise changes with $N$, as permitted by the gain quantifier.

## Additional fixed-horizon check

I also checked on paper that the example has a finite gain for each fixed $N\ge 2$. For a common plan, the square root of the cost is the norm of the stacked output and input residuals. Its change between truth and estimate is at most $M_N\sqrt{a^2+b^2}$, where $M_N^2=(9/4)\sum_{k=0}^{N-1}4^k$. Indeed the plant and signal discrepancies are bounded by $2^{-k}|a|$ and $2^k|b|$, and the feedforward discrepancy by $2^{k-1}|b|$.

At truth the constant plan $w/2$ costs at most $4\sigma/3$. Comparing the optimizer with that plan at the estimate and transferring both costs back gives a true square-root cost at most $\sqrt{4\sigma/3}+2M_N\sqrt{a^2+b^2}$. Its first two output terms alone cost $\sigma+\sigma^+$. Young's inequality with parameter $1/8$ gives $\sigma^+\le \sigma/2+36M_N^2(a^2+b^2)$. Summation with (37) gives a finite bound. The obstruction concerns uniformity as $N$ grows.

## Positive proof and formal scope

Using the notation of [the positive argument](proof.md), I checked the contraction of $W+V_j$ under a decreasing horizon. Each copied move uses an admissible common input. The tail estimate needs at least one stage left at both endpoints, which the threshold $m+2$ supplies after the applied move. The two residual penalties sum to at most $a\sigma(z)/4$ before conversion to the true state. The remaining negative term $-a\sigma(x)/2$ suffices after adding the observer storage. No step needs (39) or continuity of $W$. The constants precede even a varying horizon sequence.

[Gain.resolution](lean/GainResolution.lean) proves [Gain.Remark12](lean/GainQuestion.lean). Its formal scope matches the metric theorem and the explicit scalar obstruction.

* The scalar specialization [ValidData](lean/GainRequirements.lean) and [ClosedLoop](lean/GainExample.lean) encode the relevant inequalities, raw observer, stage loss and state updates. The proof includes attainment, existence of infinite runs, the forced actions for every minimizing choice, the bound at $K=2$ and the negation of uniformity. The infinite input streams in [cost](lean/GainControl.lean) represent all finite plans because only the first $N$ entries matter and any admissible input can fill the unused tail.
* The positive formal statements use [metric plant data](lean/GainPlant.lean) and the observer inequalities directly. The source specializes to these premises by using $Q,R$ distances, dividing the input and output constants in (12) by $\lambda_{\min}(R)$ and $\lambda_{\min}(Q)$ respectively, and deriving a one-step Lipschitz constant for $s$ from (35). This translation is explained mathematically. Lean does not independently derive it from a separate matrix-based transcription of the paper. The nearest-point case and unmodified in-domain case have distinct conclusions.
* The additional fixed-horizon check above is independent of the Lean theorem. No claim about the best gain or gain monotonicity follows.

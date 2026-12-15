# A gain that must grow at least quadratically

Consider the question in [Köhler, Müller and Allgöwer, Appendix B, Remark 12](https://arxiv.org/pdf/2005.12413v3#page=22). Keep the original optimizer (38), stage cost (4) and observer (36). Allow the observer and prediction maps to be defined throughout the ambient space, retaining the hypotheses on the sets specified in the paper.

**Theorem.** There is one scalar plant, one scalar exosystem and one fixed observer for which every squared gain in Theorem 3 at horizon $N\ge 2$ must satisfy

$$
\gamma_{L^2,N}\ge (N-1)^2/4 .
$$

The bound holds with any coefficient on the initial error. It uses the sum through time two and holds for every choice of minimizing plans. No singularity, unbounded control, lack of a minimizer or tie-breaking convention is involved.

## Model

Use plant state $p\in\mathbb R$, true signal $w\in\mathbb W=[-1,0]$, control $u\in U=[-1,1]$ and both quadratic weights equal to one. On the entire real line put

$$
f^p(p,u,w)=p/2+u,\qquad s(w)=\max(w,2w),\qquad h(p,u,w)=p-w,
$$

$$
c(w)=\max(-1,\min(w,0)),\qquad \pi_x(w)=c(w),\qquad \pi_u(w)=c(w)/2.
$$

The stage cost is $(p-w)^2+(u-c(w)/2)^2$ and $\sigma(p,w)=(p-c(w))^2$. Take observer gain column $(0,-3/2)^\top$ in (36). For $x=(p,w)$ and estimate $z=(\hat p,\hat w)$ its recursion is

$$
\hat p^+=\hat p/2+u,\qquad
\hat w^+=s(\hat w)-\tfrac32((p-w)+\eta-(\hat p-\hat w)).
$$

[Lean definitions](lean/GainExample.lean) · [Specialized assumptions](lean/GainRequirements.lean) · [Verification of the assumptions](lean/GainValid.lean)

## Assumptions

* On $\mathbb W$, both $s$ and $c$ are the identity, the reference input is strictly interior and (2) holds. Absolute distance satisfies (35). The true signal stays in its compact set. All plant states are allowed.
* Take $V_s(p,q,w)=V_o(p,q,w)=(p-q)^2$. The comparison constants are one. With common control, (3) holds globally with contraction $1/4$ and identity input feedback. For (12), the square of $(p-q)/2+u-v$ is at most $(p-q)^2/2+2(u-v)^2$. The additional output term may have coefficient one.
* All data are globally Lipschitz. In particular $s$ has slopes one and two, clipping is nonexpansive, and $\sqrt{V_s}=|p-q|$ is 1-Lipschitz in $p$. This meets Assumption 17 even off $\mathbb W$.
* Put $a=p-\hat p$, $b=w-\hat w$, and $E=36a^2+b^2$. The squared estimation error is between $E/36$ and $E$. Since $s(w)=3w/2+|w|/2$, the next errors are $a/2$ and $(|w|-|\hat w|)/2+3(a+\eta)/2$. Twice applying $(r+s)^2\le 2r^2+2s^2$ yields $E^+\le E/2+9\eta^2$. The squared correction is $9(a-b+\eta)^2/4\le27(E+\eta^2)/4$. These are (37) for every pair of current states and every noise value, with constants independent of the horizon.
* For every estimate the finite objective is continuous on compact $U^N$. Choosing a minimizing plan at each estimate and iterating the equations produces an infinite trajectory. [Lean existence proof](lean/GainRun.lean)

## The optimizer must saturate

Write $n=N-1\ge1$. Start both states at $(0,0)$ and use $\eta_0=-2/n$ followed by zero noise. The zero plan has zero objective. Every minimizing plan starts with zero because the first input penalty is its square. At time one the true state is still zero and the estimate is $(0,d)$, with $d=3/n$.

Denote the $j$-step cost under a fixed plan $v$ by $J_j(p,w;v)$. For $p\le q\le 2$ and $w\ge0$,

$$
J_j(q,w;v)-J_j(p,w;v)\le(q-p)(8-2jw).
$$

At zero stages this holds by $q\ge p$. For the induction, the stage difference is $(q-p)(p+q-2w)\le(q-p)(4-2w)$. The successor states remain ordered and at most two, their gap halves and the signal doubles. Applying the bound for $j$ remaining stages adds at most $(q-p)(8-4jw)/2$. The sum gives the bound for $j+1$.

At the time-one solve change the first action from $v_0$ to one and leave the tail fixed. Write $b=1-v_0\ge0$. Since $c(d)=0$, the immediate cost increase is $1-v_0^2\le2b$. The next state gap is $b$ and the common signal is $2d$. The $n$-stage tail changes by at most $b(8-4nd)=-4b$. Every plan with $b\gt 0$ strictly improves under this replacement. Thus **every** minimizer has first action one. [Lean comparison for every finite plan](lean/GainOptimizer.lean)

## The obstruction

At time two the true plant is one and the true signal is zero, so $\sigma(x_2)=1$. The initial term in the proposed estimate vanishes and the noise energy is $4/n^2$. All terms in the left sum are nonnegative. Hence $1\le 4\gamma_{L^2,N}/n^2$, proving the bound. Given any proposed finite gain and threshold, take $n$ larger than both the threshold and four times the gain. This violates the estimate even if the initial coefficient depends on the horizon.

[Lean lower bound](lean/GainFailure.lean) · [Quantifiers and contradiction](lean/GainResolution.lean)

The signal instability is confined to the continuation above zero. In (35) both arguments belong to $\mathbb W$. Starting from $0$ and $d\gt 0$ produces separation $2^j d$ after $j$ predictions, so the ambient form of (39) cannot be deduced from those assumptions. Imposing (39) separately, requiring the regulator equations globally, or projecting before the solve changes what must be analyzed. The [positive theorem](proof.md) addresses the original domain and the projection option.

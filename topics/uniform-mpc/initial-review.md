# Independent review of the uniform noise gain argument

*Historical review of [the first draft](https://github.com/ProgramComputer/open-math-research/commit/c2da37353196f68aa0a71505498678f698799340). The [final verification](verification.md) includes the subsequent formal work.*

This was a blind, agent-assisted mathematical review. I used the anonymized argument, the five Lean source files and Köhler, Müller and Allgöwer, [*Constrained nonlinear output regulation using model predictive control*, extended version, arXiv:2005.12413v3](https://arxiv.org/abs/2005.12413v3), dated June 1, 2021. I checked the mathematical content of the Lean statements and proof strategy by inspection. This report makes no build, kernel replay or axiom audit claim.

## Verdict

The positive argument proves the uniform gain conjectured in [Remark 12, p. 22](https://arxiv.org/pdf/2005.12413v3#page=22) for the original prediction model on its stated domain, along every trajectory on which each estimate supplied to (38) belongs to that domain. Both constants in [Theorem 3, p. 21](https://arxiv.org/pdf/2005.12413v3#page=21) can be uniform, even for varying sufficiently large horizons. The proof leaves the optimization problem unchanged in this case.

The distinction about estimates is essential. The printed hypotheses do not ensure that every noisy solve is defined on the stated domain. If arbitrary globally Lipschitz continuations are allowed to make the ambient solves well-defined while retaining (2) and (35) on the paper's specified sets, the two examples each disprove a uniform gain. Neither example challenges the in-domain theorem. I found no substantive mathematical gap in these scoped conclusions. I would not present either conclusion alone as settling every reading of Remark 12.

## The domain in the source

In [§II-A, p. 2](https://arxiv.org/pdf/2005.12413v3#page=2) the exosystem stays in a compact positively invariant $\mathbb W$. Both regulator maps have domain $\mathbb W$, and (2) is required there. [§II-B, p. 3](https://arxiv.org/pdf/2005.12413v3#page=3) defines $X=\mathbb R^{n_p}\times\mathbb W$. In [Appendix B, p. 20](https://arxiv.org/pdf/2005.12413v3#page=20), (35) uses $V_w$ defined on $\mathbb W^2$. Assumption 13 removes the plant constraints, and (36) allows estimates in $\mathbb R^n$. Equation (38) takes the estimate itself as its initial state. Nothing in (37) forces membership in $X$. Even an arbitrarily small estimation error may cross its boundary.

The ambient quantifier in Lemma 2 is part of a purported implication. Assuming its conclusion independently would strengthen the hypotheses of Theorem 3. The same distinction applies to the use of (8) at estimates. Projection at solve time would change (38).

## Reconstruction of the examples

For both systems, each exosystem trajectory starting in $[-1,1]$ is constant and the regulator pair $(w,w/2)$ is strictly feasible and satisfies (2). The squared plant difference contracts by $1/4$ under a common input, as required by Assumption 14. With two different inputs its next value is bounded by $(p-z)^2/2+2(u-v)^2$, which suffices for [Assumption 5, p. 5](https://arxiv.org/pdf/2005.12413v3#page=5). Absolute exosystem difference satisfies (35) there. The stated maps meet Assumption 17. In particular the two-output linear map has squared Frobenius norm seven.

Write the true state minus the estimate as $(e_p,e_w)$. With the two outputs, the innovation used by (36) is $-e_w+\eta_2$ in the second component. Thus $e_p^+=e_p/2$ and $e_w^+=(d-3/2)e_w+(3/2)\eta_2$, where the secant slope $d$ of $s$ lies in $[1,2]$. This gives (37) with the proposed Euclidean squared storage, contraction $1/2$, and all three noise or correction coefficients $9/2$. With the single output the innovation becomes $e_p-e_w+\eta$, so the last noise term in the error update becomes $(3/2)(e_p+\eta)$. Then

$$
36(e_p^+)^2+(e_w^+)^2\le 18e_p^2+e_w^2/2+9\eta^2.
$$

The correction squared is at most $(27/4)(e_p^2+e_w^2+\eta^2)$, giving the asserted bound. The storages define functions of the estimate and time for each true trajectory as in Assumption 16.

At time zero the constant control $1/2$ realizes zero cost in (4), and the input penalty forces this first action for every optimizer. By (36), $\eta_0=(0,-2/(N-1))$ or $\eta_0=-1/(N-1)$ gives a time-one estimate $(1,1+\delta)$, where $\delta$ equals $-3/2$ times the nonzero noise component. The true state stays $(1,1)$ at that step. In the prediction from (38), $w_k=1+2^k\delta$, $p_k\le2$ by induction, and changing only $v_0$ gives derivative $2^{1-k}$ for $p_k$ at $k\ge1$. In both examples the contribution from those later plant terms to half the cost derivative is at most

$$
\sum_{k=1}^{N-1}2^{1-k}(1-2^k\delta)\le 2-2(N-1)\delta.
$$

The first input term adds $v_0-1/2\le 1/2$. The second output, when present, adds $2(2v_0-1-\delta)\le2$. For $\delta=3/(N-1)$ with two outputs or $3/[2(N-1)]$ with one, the respective upper bounds are $-3/2$ and $-1/2$. Unchanged tails are feasible throughout the interval for $v_0$. Every optimizer takes $u_1=1$, so the true plant reaches $3/2$ and contributes $1/4$ to the left side at $K=2$. The initial term vanishes. Dividing by the impulse energies gives the two lower bounds $(N-1)^2/16$ and $(N-1)^2/4$ on the coefficient of squared noise. These examples concern uniformity as $N$ grows. They do not disprove existence of a finite coefficient for each fixed horizon.

I also checked the separate observation about (9). With identity $s$ and the altered input regulator, $(3/2,3/2)$ is fixed by $u=3/4$, has zero cost and has $\sigma=1/4$. The left side of (9b) would be zero while its right side is negative. This observation only tests applying (9) outside $X$.

## Positive estimate

On $X$ the common admissible control set is compact, all controls preserve $X$, and the finite-horizon costs are continuous. The regulators and (3) give the geometric upper bound (8). The scaling by the **smallest** eigenvalues of the cost matrices in the proposed proof of (9) is correct. It bounds the two positive terms of (12b) by the actual stage penalties. In the comparison for (39) one freezes the exosystem argument at the second trajectory's value before applying (3a). This yields the stated recursion and constant. The proposed $c_\sigma$ follows by squaring a Cauchy–Schwarz bound, and $c_\ell$ follows by the weighted quadratic inequality.

For the copied prefix, the telescoping sum controls the states at indices $1,\dots,m$ since $N\ge m+1$. Consequently the selected prefix is nonempty and fits both horizons. The fresh tail introduces $2\gamma_s A/m$ times the original state measure. The reverse comparison bounds the entire optimized value because relaxing the prescribed first action can only decrease it. Substituting the two estimates gives precisely the claimed coefficient of $\sigma(x)$ and error factor $F$. In particular $(2\theta+\theta^2)\gamma_s\le\epsilon_o/4$ and $(3+\theta)T\le\epsilon_o/4$. The remaining decrease is at least $\epsilon_o/2$ per unit of $\sigma$ before the error term. Summing through $K$ and using (37a,b) gives the displayed $C,G$. This works with the same true-state storage for all horizons and requires no continuity of $W$.

Nearest-point projection of the exosystem at solve time gives the stated squared factor four by comparison with the true exosystem and the triangle inequality. This variant assumes the original observer remains defined and obeys its storage bounds for the controls actually used.

## Lean coverage

`Gain.uniform` proves the abstract proposition `Gain.UniformGain` in the supplied source. The existential constants precede the horizon sequence, and the summation includes both endpoints. The actual horizon is `n t + 1`. The common types for states and controls, existence of Bellman optimizers and the test inequality, value and storage bounds, dissipation, one-step squared-distance growth, state comparison and stage perturbation are hypotheses of `Gain.Model`. On $X$ these follow on paper by compactness, dynamic programming with $V_0=0$, (8), (9), (39) for one step and (40a,b). The observer hypotheses for the sequences follow from (37a,b), taking $e_t=\Vert \hat e_t\Vert ^2$ and $v_t=\Vert \eta_t\Vert ^2$ in the unprojected in-domain case.

The formal route differs from the written fixed-horizon storage proof. It uses contraction of $W+V$ along an optimizer as the remaining horizon decreases. The comparison copies a fixed number of controls, so even a growing one-step distance factor appears only a fixed number of times. The drift estimate uses the value at the next estimate and a triangle bound on the correction, then adds a multiple of observer storage. I found the quantifiers and inequalities consistent with the in-domain conclusion.

Formal coverage of the source question is **partial**. The supplied files leave the passage from the paper's dynamics and assumptions to the abstract fields, and the two concrete lower-bound examples, outside Lean. The abstract theorem supplies no assertion that (36) keeps estimates in $X$.

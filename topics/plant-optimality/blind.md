# Independent blind review of the counterexample to Conjecture 2

**Verdict.** The argument disproves Conjecture 2 as printed in [Faulwasser and Pannocchia, 2019](https://doi.org/10.1021/acs.iecr.9b00782), p. 13591. Each of the two alternative plants separately defeats both plant equalities in (25) for arbitrarily large horizons. I found no substantive mathematical gap.

This was an agent-assisted blind review. I used the supplied journal article, the anonymous argument and the eleven Lean source files. I checked the mathematics and the scope of the Lean statement by inspection. I did not build Lean, audit an axiom report or replay an export.

## Meaning of the claim

Table 1 and (1) on p. 13584 specify the starred plant quantities through an argmin. The introduction on p. 13583 informally associates plant optimality with matching KKT conditions. That weaker property survives this example. The distinction matters even if one only seeks a local minimum, since the first alternative gives a strict local maximum. The second alternative demonstrates failure of global minimization even with a strict local minimum and attraction in the two feedback coordinates.

I found no assumption of convexity of the reduced plant objective, uniqueness of its stationary point, or sufficiency of KKT conditions in the conjecture. Smoothness, existence of optimizers and single-valuedness of the steady maps hold here. The plant equalities can be written as $x-u=0$ and $y-P(x)=0$. Their gradients are independent, and the sole inequality is strictly slack. This also addresses the constraint qualification discussed on p. 13585.

## Reconstruction from the journal

**Observer and steady maps.** With the prescribed gains, (13)–(15) give the updated offset $y_p-w_-$ and leave the state prediction $w_-$ unchanged. On nominal data $y_p=x+D$ the next prior is $(u,D+x-w_-)$, hence a second step recovers the exact augmented state for any input. This meets the nominal observer requirement on p. 13589. The fixed-state equation gives $x=u$ for every input and offset. The plant map $P(u)$, augmented model map $u+d$ and their input derivatives are smooth and single-valued, covering the wording of condition 3 and note e on p. 13597.

**Optimization and turnpike.** In (23), the state part of the sum contributes $w-u_{N-1}$ after cancellation of the linear input terms. The positive terminal penalty adds $L u_{N-1}$. Up to a constant the result for $N\ge 1$ is

$$
\sum_{i=0}^{N-1}(u_i-c)^2+(L-1)u_{N-1},\qquad c=1-m/2.
$$

Every sequence is feasible. Thus all inputs equal $c$ except for the last, which is $c+(1-L)/2$. The Hessian in the inputs is $2I$. Equation (6) with the modified output gives $\lambda_N=L$, $\lambda_i=1$ for $i\lt N$ and $2(u_i-1)+m-1+\lambda_{i+1}=0$. These are satisfied, with zero inequality multipliers. Under the steady constraint, the cost excess at $u$ over $c$ is $(u-c)^2$. The unique steady optimum has state and input $c$, adjoint $1$ and lies in the interior of $Z=\mathbb R^2$. For every choice of the five frozen parameters, every optimal triple agrees exactly with this steady triple outside the two possible stages $0,N-1$. This is stronger than the count required on p. 13585. The terminal point, if included separately, costs at most one more exception.

**Closed loop.** Since $z$ vanishes at both 0 and 1, the output corrections vanish to order at least two there, and to order four on the second alternative. The measurements are therefore the nominal ones at those states. The exact input derivatives are one at both inputs. At the initial solve $m=d=0$ and $L=0$. The last input is $3/2$, while the applied and midpoint inputs are both $1$ for $N=2n$ with $n\ge 2$. The midpoint adjoint is $1$. Equations (18) and (24) thus leave the modifier zero and set both estimates to $1$. The new plant state and predicted state are $1$ and the predicted offset is zero. The next measurement residual vanishes, and every subsequent solve and update reproduces the same record. The implicit steady targets in (17) also have output and input $1$ because the modifier and offset vanish. The same fixed plants work for all these horizons and all allowed gains.

**Actual plant objective.** From (1) the reduced cost is $J(x)=(x-1)^2+P(x)-x$. I checked both claimed factorizations of $J(x)-J(2)$ by exact rational interpolation. Their residuals have degree at most one in $a$ and ten in $x$, and vanish for $a\in\lbrace 1,2\rbrace$ and each integer $-5\le x\le 5$. For $z\ge -1/4$, the first factor $A_1$ is at least $7/12$. In $A_2$ the coefficient of $a$ is $(2z+2)z^2+(z+2)^2\gt 0$. At $a=1$, dropping nonnegative squared terms gives $A_2\ge 15/4-47/48\gt 0$. Consequently $J(x)-J(2)\ge (x-2)^2/3$ in both cases. The unique optimal input is $2$, and the optimal outputs are $4/3-4a$ and $5/3-16a$, respectively. Both differ from $1$. The cost gaps $4a-1/3$ and $16a-2/3$ exceed $a$. At $1$ the reduced second derivatives are $5/3-6a$ and $2$, which verify the claimed local extrema.

**Additional attraction claim.** For the gradient sampled at the current input estimate, $v^+-1=-m/2$. The zero second derivative of $P_2$ at $1$ gives the required local bound on $|P_2'(v)-1|$. The maximum of $|m|$ and $|v-1|$ decreases by a factor at most $1-\sigma/2$ in that neighborhood. This proves the stated bound for those two variables of any valid perturbed trajectory.

The discussion of dissipativity on pp. 13585–13587 gives background sufficient conditions for other results. The conjecture directly assumes the turnpike. Even the frozen modified stage cost here admits strict dissipation. With $S(x)=(x-c-1)^2/2$, the stage cost minus its steady optimum minus $S(u)-S(x)$ equals $((u-c)^2+(x-c)^2)/2$.

## Lean coverage

The supplied theorem `Economic.resolution : Economic.Claim` in `PlantResolution.lean` is an end-to-end scalar counterexample statement. The following points support that judgment.

- `PlantBase.lean` specifies the concrete dynamics, stage cost, constraint and modified output. Its `Optimal` compares against all feasible plans including the terminal cost. Eliminating the output by substitution is exact. Values outside the finite horizon have no role in the optimization.
- `PlantQuestion.lean` defines `TrueOpt` over all feasible plant triples with uniqueness. `Maps`, `Adjoint`, `steady` and `Turnpike` cover the steady maps, derivative equations, interior optimality and uniform exception count. Omitting the constant inactive inequality from the derivatives is valid. `PlantSolve.lean` and `PlantTurnpike.lean` establish existence and the bound for every optimal plan with an associated adjoint.
- `Run` and `Update` encode a common initialized record with measurement correction, full optimization, application of the first input, midpoint updates and exact derivatives. `Settles` includes eventual equality of entire frames, limits and the eventual steady target. `Fails` negates each required plant limit separately and proves the unique true optimum and the gap. Although `CorrectLimit` isolates only necessary plant equalities of (25), their failure suffices to refute the entire conjunction. No formalization of the general multidimensional implication is needed for this witness.
- `PlantStatement.lean` includes the two-step observer identity and a geometric estimate for the two coordinates of any valid perturbed trajectory. The latter does not separately assert existence of a trajectory from every perturbation. The central counterexample supplies actual runs. The local attraction statement in the argument is expressly conditional on a valid trajectory.

**Minor notation issue, no effect on the verdict.** Algorithm 2 initializes a barred input and an unadorned adjoint, then uses estimated quantities in (23)–(24). The proof and Lean take both initial estimates to be zero. Algorithm 2 requests the derivative at the current estimate, whereas (18) displays a barred target. The formalization follows the algorithm. On the exhibited runs the two possible first queries are $0$ and $1$, and all subsequent queries are $1$. Both give the identical exact derivative. The proof already identifies this distinction. I did not check a separate manuscript version. The geometric estimate should retain its stated sampling convention.

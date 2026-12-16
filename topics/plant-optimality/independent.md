# Agent-assisted independent reconstruction

I checked Timm Faulwasser and Gabriele Pannocchia, [Toward a Unifying Framework Blending Real-Time Optimization and Economic Model Predictive Control](https://doi.org/10.1021/acs.iecr.9b00782), *Industrial & Engineering Chemistry Research* 58 (2019), pp. 13583–13598. I was given the three plant formulas and reconstructed the controller and its costs from the journal equations before comparing the proposed proof and Lean files. This is an independent mathematical check with the candidates supplied.

**Verdict.** The two perturbed plants disprove Conjecture 2 as expressed by (25) on p. 13591. In (1a) on p. 13584 the stars denote an actual minimum. Both the input and output identities fail on each plant. The introduction on p. 13583 also discusses plant optimality in terms of matching KKT conditions. Both examples satisfy those first-order conditions at the limiting point. One example even excludes a guarantee of local minimality.

## Reconstruction of the controller

I used (13)–(15) and (18) on p. 13589 and Algorithm 2 with (23)–(24) on p. 13591. With the gains in condition 1, prior predictions $(w,e)$ and measurement $y_p$, the correction gives $(w,y_p-w)$. The next prediction is $(u,y_p-w)$. On nominal data with state $x$ and true constant offset $D$, the next predicted state is exact and the next predicted offset is $D+x-w$. Another iteration gives the exact augmented state for any inputs. The plant and augmented steady maps are $P(u)$ and $u+d$ because $x^+=u$. These polynomials and their derivatives are single-valued everywhere, covering condition 3 and note e on p. 13597.

Freeze arbitrary estimates $(w,d,v,L)$ of state, offset, input and terminal adjoint, and arbitrary modifier $m$. Every input vector is feasible since $g=-1$. With the sign convention in (6) on p. 13585, backward stationarity gives

$$
\lambda_N=L,\qquad \lambda_i=1,\qquad
u_i^\star=(3-m-\lambda_{i+1})/2 \quad (0\le i\lt N).
$$

The state derivative of the modified stage cost is one, the state derivative of the dynamics is zero, and the inactive inequality has multiplier zero. The control derivative of the modified stage cost is $2u_i-3+m$. To check that these equations find the global solution, perturb the controls by arbitrary $h_i$. With the initial state fixed the state perturbations at stages $1$ through $N$ are $h_0$ through $h_{N-1}$. Their total linear contribution including the terminal penalty is $\sum_{i\lt N}\lambda_{i+1}h_i$. This cancels the linear control terms, leaving exactly $\sum_{i\lt N}h_i^2$. The zero horizon has no input choice.

The modified steady cost at $x=u$ is $(u-1)^2+d+m(u-v)$. Its unique minimizer $c=1-m/2$ is interior and has adjoint one. For any horizon every stage triple except possibly indices $0$ and $N-1$ equals $(c,c,1)$. This verifies the count on p. 13585 and conditions 4 and 5 for arbitrary frozen data. Even counting the terminal endpoint separately costs at most one additional exception.

For $N=2n$ with $n\ge 2$, both indices $0,n$ precede $N-1$. Starting from zeros, the measurement and model prediction agree. Every plant has $P(t)=t$ and $P'(t)=1$ at $t=0,1$. Hence the exact gradient query at $v=0$ leaves $m=0$ under (18), independently of $0\lt \sigma\le1$. The applied input and the two midpoint estimates are all one. At the next step the true and predicted states and measured output are one, the offset remains zero and the query at $v=1$ again returns one. The entire frame repeats, including the horizon solution. This checks condition 2 and convergence for unboundedly many horizons on each fixed plant.

The journal initialization line uses a bar on the input and an undecorated adjoint. I assigned its zeros to the estimates needed by (23). Algorithm 2 explicitly requests the gradient at the current estimated input, whereas (18) uses a barred input. Using the newly estimated or steady input would give the same gradients along these runs. The extra statement about attraction below uses Algorithm 2's current estimate.

## Independent comparison of plant costs

Write $J(x)=(x-1)^2+P(x)-x$, $z=x(x-1)$ and $t=x+1$. The nominal minimum is uniquely at one. For the two perturbations I obtained

$$
J(x)-J(2)=(x-2)^2(2-t^2)/6+(z-2)^2R,
$$

$$
R_1=a(z+1),\qquad R_2=a(2z^3+3z^2+4z+4)-(z+2)^2/48.
$$

Since $z\ge-1/4$ and $a\ge1$, $R_1\ge3/4$. The cubic in $R_2$ is at least $5z^2/2+3$ and $(z+2)^2\le2z^2+8$, giving $R_2\ge3/4$ as well. Substituting $z-2=(x-2)t$ gives a lower bound $(x-2)^2/3$. Thus both minima are unique at two. Their costs are $1/3-4a$ and $2/3-16a$, respectively, and their optimal outputs are $1+J(2)$. Each gap from $J(1)=0$ exceeds $a$. At one, $J'(1)=0$ and the two second derivatives are $5/3-6a\lt 0$ and $2\gt 0$, respectively.

For the fourth-power perturbation, the output curvature vanishes at both queried inputs. In a sufficiently small closed neighborhood of one, $|P'(v)-1|\le |v-1|/2$. For any valid updates starting there with equally small modifier, the maximum of $|m|$ and $|v-1|$ shrinks by a factor at most $1-\sigma/2$, since $v^+=1-m/2$ and $m^+=(1-\sigma)m+\sigma(P'(v)-1)$. This confirms local attraction for these two coordinates.

## Formal scope and reproduction

I compared the written proof with all eleven Lean source files. The problem, observer, horizon, steady target, exact derivative query, and settling conditions in PlantBase, PlantQuestion and PlantStatement implement the scalar specialization above. The type Economic.Claim is specified separately from the proof. Its failure predicate checks both wrong limits and excludes matching any true optimizer. The existential common run suffices to disprove a universal implication. Uniqueness of in-horizon inputs and the derivative equations also exclude dependence on tie breaking. The geometric estimate quantifies over valid perturbed trajectories. The formalization establishes the counterexamples directly, with the identification of the journal notation and the implication from unbounded even horizons to failure of a sufficiently-large-horizon guarantee explained in prose. I found no substantive discrepancy.

Run the accompanying [replication.py](replication.py) with Python 3. Passing the Lean export path additionally checks the theorem type and axiom declarations.

    python3 -I replication.py
    python3 -I replication.py solution.ndjson

Both checks passed. The script interpolates the quadratic objective gap in all input and controller coordinates for $N=0,\ldots,12$, using the origin, each unit vector, and all sums of two unit vectors with repetition. It verifies the two plant identities by interpolation in $x$ and $a$ and recovers the derivatives by Newton interpolation. The arbitrary-horizon argument is given above.

I compared the reviewed Lean sources byte for byte with the copies beside the export. The exported theorem Economic.resolution has type Economic.Claim and the three exported axioms are propext, Classical.choice and Quot.sound. The SHA-256 of the checked file was 59366277c0e6ba95bb00c411d2b7eb813ae95364bcdbf43f552302f1bb06d9b1. This structural inspection supplements the proof checks. I did not rebuild or replay the proof in this review.

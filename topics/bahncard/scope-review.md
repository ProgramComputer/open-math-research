# Scope review of the Bahncard bisection results

Independent agent-assisted review, 26 December 2026. [Tracking issue 738](https://github.com/ProgramComputer/open-math-research/issues/738).

**Judgment.** The proposed argument establishes convergence for exact integration with an explicit boundary test. Forward Euler on the fixed mesh in the paper fails to converge to the optimum as the bisection tolerance alone goes to zero. I checked the stronger two-sided bound for every positive integer mesh denominator at zero risk aversion. I found no mathematical obstruction to either claim with the conventions below.

I compared the published definitions with the draft argument and the Lean sources. I did not develop the proof. This was a scope review, separate from a blind review, a manuscript readability review, a build or a kernel replay. The manuscript was still in preparation. The review covers the 26 files matching `B*.lean` in filename order, with SHA-256 of the concatenation `61d5a636e8c90a471c748b208a1cb88b2e1ac0f3cf702ea9d0a5218cf645c0c0`.

## What the source asks

Lukas Himmelreich, Nicolas Christianson and Adam Wierman, [*Risk-Sensitive Peak-Aware Energy Scheduling: Competitive and Learning-Augmented Algorithms*](https://doi.org/10.1145/3744255.3811739), e-Energy ’26, pp. 240–271. I checked the rendered [printed pp. 242–243](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=4) and [p. 247](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=9) of the ETH copy.

Theorem 4.1 gives the differential system and a conditional optimality statement. The unnumbered conjecture in §4, in the right column below Figure 1, concerns convergence of bisection to the optimal risk-sensitive competitive ratio. The authors use an Euler step of 0.01, reject upward excursions above one and reject decreases in the opposite direction. They give no tie rule when neither event occurs. The continuous and fixed-step conclusions need separate statements. Credit the source for the equations, proposed search and equal-ratio approach, including [Appendix F, pp. 261–263](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=23). The expected-cost optimum is prior work, credited on p. 243 to [Rudolf Fleischer](https://doi.org/10.1016/S0304-3975%2800%2900266-8). See also Remark 4.1 and Appendix I of the e-Energy paper for their discussion of oscillating competitors.

## Distribution and objective

In `BQuestion`, `Market` takes $b=\beta\in(0,1)$ and $p=1-\delta\in(0,1]$. The price $C$ and duration $T$ are positive. The normalized time and ratio are $t=(1-b)T/C$ and $\alpha=1+(1-b)\lambda$. This maps the search endpoints to $1$ and $2-b$ and preserves midpoints and order.

`Law` is a continuous nondecreasing CDF on the finite line, zero through zero and bounded above by one. Its missing mass is the probability of never buying. Conversely any such function specifies a threshold by taking its generalized inverse at a uniform draw, using infinity when the level is never reached. No density is required. In `billCDF`, purchases by $t$ contribute $F(\min(t,(z-bT)/C-1))$ at bill level $z$. Nonpurchases add $1-F(t)$ exactly when $z\ge T$. This agrees with §2.2, including equality in the purchase test.

For the bill CDF $H$, write $Q$ for its lower quantile and $M=T+C$ for an upper bound. This bound need not be attained. For $0<u<1$, $Q(u)\le z$ iff $u\le H(z)$. Integrating this indicator over $\delta<u<1$ and $0\le z\le M$ in either order gives

$$
\int_\delta^1(M-Q(u))\thinspace du=\int_0^M (H(z)-\delta)_+\thinspace dz.
$$

Thus `risk` is precisely Definition 2.1, equation (1), even if the quantile cuts an atom at $T$. The Lean definition uses the CDF side directly. `SumTo` and `area` give the lower Darboux integral for the monotone integrand, which vanishes to the left of zero. `Meets` encodes the bound for every positive duration, equivalent to the supremum bound in Definition 2.3 because the offline bill is positive. `Best` asserts attainment and comparison against every feasible ratio of every continuous law.

## Checks on the exact argument

1. In `BScale`, `BBill` and `BCut`, changing variables to $z=C(1+x)+bT$ places $T$ at $x=t-1$. The excess CDF above $\delta$ is $\max(0,F(x)-\delta)$ below that point and $\max(0,p-F(t)+F(x))$ from there to $t$. Splitting the latter interval at $t-a$ gives the cost formula in the draft. A minimizing `Cut` has $a=1$ for a gap below $p$, or $F(t)-F(t-a)=p$ for an interior cut. Every cut gives the same cost. `risk_cost` and `bench` compare it with the actual bill and the offline benchmark in original units.

2. In `BRecord` the two requirements on a path give its capped running maximum. An earlier witness suffices for the lower inequality. Monotonicity extends the current upper inequalities to the entire history. The supremum construction allows discontinuous intermediate subsolutions. The positive cutoff gives time regularity before differentiating. In `BLength` the uniform lower bound on a contact length follows by descending a height of $p/2$ and applying the earlier contact estimate. At height at most $jp/2$, Lean uses $(p/6)^j$, which suffices with the draft's cutoff. `BCompare` controls the most recent time interval of length $h/2$ separately, so its unknown difference can be absorbed. This gives comparison, uniqueness and continuous dependence on bounded time intervals.

3. Write $c=p(1-b\lambda)$ and $K=1-bp\lambda=\delta+c$. The stop condition in `BFreeze` is $t\ge1$ and $F(t)-\min(F(t-1),\delta)\le c$. A constant continuation then has a unit gap at most $c<p$ for interior trials. Length one minimizes cost and its gain cannot increase. The comparison proves the record stays constant. Before the stop or cap, active gains increase immediately and first contacts yield equal cost. If $F(N)\le K$ and no stop occurred by an integer $N$ with $Np(1-b)>1$, every unit increment through $N$ would exceed $p(1-b)$, impossible. If $F(N)>K$, the unit gain grows at a rate bounded below by $F(N)-K$ from $N+1$ until a hit. `BTerminal` and `BRoot` therefore use a finite decision time without assuming a uniform time to actual overshoot. Weak monotonicity of the record and strict decrease of $K$ give strict separation of the terminal signs. This does not establish the source's empirical observation about strict ordering of unrestricted trajectories after rejection.

4. In `BPivot`, `BError` and `BRate`, the right slope comes from a minimizing length at the current time and one just to the right. Before time one the rates are $F+p\lambda$ and $p(1+\lambda)/a$. When $F(t)=p$ at $0<t<1$, all lengths from $t$ to one minimize. Strict increase to the right forces the limiting length $t$, with inverse argument zero. The printed weak inequality assigns the left rate there. At time one use the new time regime for the right rate. For $s=F(t-1)$ the rates in (8), (9), (10) reduce to $F-K$, $F-s-c$ and $pb\lambda/a$, respectively. At $s=\delta$ the first two formulas agree. At gap $p$ after time one, strict increase gives $a=1$ and the last two agree. The residual comparison works both ways. A continuous residual with zero right derivative is constant by the tilted maximum argument. This avoids assuming that gap switches are isolated. A literal two-sided derivative at every printed switch would be inappropriate.

5. `BUnique` establishes uniqueness up to the first boundary and equality of terminal values. `BSteady` proves that the root continues globally at $K$, satisfying the system and exact cost at every positive duration. In `BLower`, at the first positive level $e$ of a rival's advantage in CDF, the loss in the previous tail integral is at most $e(t-1)_+$. For a claimed smaller parameter $\mu$, taking $0<e\le pb(\lambda-\mu)$ leaves a strictly positive budget difference. A rival everywhere below the root path fails for sufficiently large duration since its tail integrand is at most $c$. This covers arbitrarily many crossings near zero. It proves optimality without claiming uniqueness of all optimal policies.

## Boundary events and ties

`Shot` imposes the right differential equation before the first boundary. Its global law allows a frozen extension after rejection. The endpoint says that the value has reached one or the prescribed right-hand side has become nonpositive. In particular the right derivative of a frozen rejected path need not be the derivative prescribed by the system at the endpoint.

The following local checks explain why this is the exact first-failure sign test in the paper.

- At a stop $r$ with $y=F(r)<K$, the gap is strictly below $p$. For a short interval after $r$, the past is known. The continuation satisfies $Y'=Y-D$ with $D(u)=c+\min(F(u-1),\delta)$. Here $D(r)\ge y$. If equality holds, $F(r-1)<\delta$ and the past increases strictly to the right of $r-1$. Thus $D(u)>y$ immediately after $r$ even in the equality case. Multiplying $Y-y$ by $e^{-u}$ gives a strict decrease below $y$, and then $Y'<0$. At $y=K$, the delayed value is at least $\delta$ and the constant continuation solves the equation.
- At a hit of one, the continued rate is positive. Before time one the inverse rule applies just after the hit, including $p=1$ where the initial inverse argument is zero. At or after time one, if $F(r-1)\ge\delta$, the delayed value is strictly above $\delta$ immediately afterward, giving rate $Y-K$. Otherwise the gap exceeds $p$ and the inverse rule applies. For an inverse rule the argument at the hit is $1-p<1$. The required inverse values lie on a strictly increasing portion of the known past separated from $r$. There the earlier right rates are bounded below locally by a positive constant, using the positive live margin on compact post-unit intervals and the positive lower bounds in the other branches. This makes the inverse locally Lipschitz. The scalar equation therefore continues briefly with positive rate.

One can also infer uniqueness of the admissible parameter among global laws satisfying the right-rate equations. If such a law ever exceeds $K$, equation (8) applies from one unit later with a positive lower bound on the rate, contradicting boundedness. Thus $F\le K$ and `Horizon.stops` gives a first stop by continuity. Before it all right rates are positive, forcing strict increase. This gives a `Shot`. A lower stop would force a decrease, so its value must be $K$. This converse is a consequence of the argument, beyond the explicit quantifiers in `ExactClaim`.

The exact test has three outcomes. A hit of one lowers the upper endpoint. A stop below $K$ raises the lower endpoint. A stop at $K$ identifies the exact answer. `BSearch` collapses both endpoints in this last case. For every signal obtained from shots, the brackets contain the optimum and have width at most $2^{-i}$ after $i$ comparisons, or $(1-b)2^{-i}$ in ratio units. A signal exists by choosing a shot at each interior parameter. All choices agree on the terminal value.

## Independent reconstruction of the aligned mesh result

Let $p=1$, $n\ge1$ be an integer, $q=1+1/n$ and $j=n$ or $n+1$. The former switches before stepping from time one, the latter uses the printed pre-unit rule once more at equality. Before a first failure all values lie between zero and one and the previous delayed value is nonnegative. The inverse branch cannot occur. At delayed value zero formula (9) gives the same post-unit rate as (8). Thus the recursion in `BEulerClaim` agrees up to first failure, including equality at one.

For $0<\lambda<1$, direct iteration gives

$$
F_k=(q^k-1)\lambda\quad(0\le k\le j),\qquad
F_{j+i}-K=q^i\big((q^j-1+b)\lambda-1\big)\quad(i\ge0).
$$

The first phase increases strictly. Any overshoot there makes the switch signal positive, even if the unrolled recursion is only algebraic after rejection. A negative signal leaves every earlier value below $K<1$ and makes the first post-switch step decrease. A positive signal precludes all decreases and forces a finite overshoot. A grid value exactly one already implies positive signal and the next step increases. A zero signal gives the constant $K$ after the switch. Hence the grid search converges to $y_j=1/(q^j-1+b)$ with the same tie rule. Both roots are interior since $q^n\ge2$ and $b>0$.

For the exact optimizer $x$, $p=1$ forces the plateau to start at one. A later start would require $F(1)>K$ while still below its terminal value $K$. Equal cost gives $F(t)=xt+\int_0^tF$ up to time one, with strict increase. For $0\le s<t\le1$,

$$
(t-s)(F(s)+x)<F(t)-F(s)<(t-s)(F(t)+x).
$$

Use the lower bound on $n$ equal intervals and the upper bound on $n+1$ equal intervals. Rearranging the latter multiplies the preceding value of $F+x$ by at most $q$, strictly. This yields $q^n x<F(1)+x=1+(1-b)x<q^{n+1}x$. Consequently

$$
y_{n+1}<x<y_n,\qquad
n(y_n-y_{n+1})=q^n y_n y_{n+1}<2,
$$

since $q^n y_n=1+(1-b)y_n<2$. This checks `BTrap` and `BGrid` without using the closed form of the expected-cost optimum. The bound on the difference of the two roots is in parameter units. Multiply by $1-b$ for the ratio bound.

For a witness independent of the tie convention, take $n=100$ and $b=1/2$. For either $j=100$ or $101$, the root is $100^j/(101^j-100^j/2)$. The denominator is greater than one and coprime to ten. No dyadic midpoint can equal it. The literal fixed-step claim therefore fails even when every trial reaches one of the two stated rejection events. This arithmetic example supplements the general Lean theorem.

## Formal scope and reporting

`BResolution` combines `Card.exact_search` and `Card.grid_search` as `Card.resolution : Card.Result`. The two witnesses for the optimum agree by mutual minimality in `Best` and $1-b>0$. The formal statements cover the CDF formulation, the exact boundary test and the two specified grid conventions. The quantile-to-CDF identity, interpretation as a random threshold, and local evolution into invalid values after rejection are mathematical explanations above. They are not additional Lean theorems in the reviewed files. Keep that distinction in the verification record. The statements exclude the notebook's separate residual, arbitrary numerical integrators, mesh refinement at positive risk aversion and operational energy-system claims. The draft's discussion of the mesh should incorporate the argument for all positive integers before publication.

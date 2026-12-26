# Independent argument review of the risk-sensitive Bahncard search

**26 December 2026 UTC · Agent-assisted review · [Issue 738](https://github.com/ProgramComputer/open-math-research/issues/738)**

**Verdict.** I accept the revised mathematical argument for the exact search with an equality test. The original draft had a false uniform bound on the time to hit one. The revision fixes that error. I also accept the counterexample to convergence with the paper's fixed forward Euler step and decreasing bracket tolerance. These conclusions concern different searches. I reviewed the Lean specification only. This report gives no proof-assistant certification or priority assessment.

## Source and scope

I checked Lukas Himmelreich, Nicolas Christianson and Adam Wierman, [*Risk-Sensitive Peak-Aware Energy Scheduling: Competitive and Learning-Augmented Algorithms*](https://doi.org/10.1145/3744255.3811739), e-Energy ’26, pp. 240–271. In the [published text, §4, printed p. 247](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=9), Theorem 4.1 assumes the optimal parameter and a valid CDF in its optimality conclusion. The subsequent unnumbered conjecture concerns finding the optimal ratio by bisection. The same page describes a numerical implementation with Euler step 0.01. It gives two strict rejection tests and leaves the exact tie unspecified.

I used [Definitions 2.1 and 2.3 and §2.2, pp. 242–243](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=4), and checked the branch calculations and comparison against [Appendix F, pp. 261–263](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=23). The model has infinite card validity, $C,T>0$, $0<b=\beta<1$, $p=1-\delta\in(0,1]$, and a continuous threshold CDF at finite arguments, with possible mass at infinity. The claim concerns the threshold problem without advice. It gives no assertion about arbitrary microgrid policies.

## Main objection and resolution

Write $t=(1-b)T/C$, $\alpha=1+(1-b)\lambda$, $c=p(1-b\lambda)$ and $K=c+\delta$. For $0<\lambda\le1$, before a stop or cap the proposed record path satisfies

$$
F(t)-\min(F(t-1),\delta)>c\qquad(t\ge1).
$$

The initial draft inferred a unit increment greater than $c$ from this inequality. That inference fails when the delayed value exceeds $\delta$. For example, set $\delta=0$ and choose $\lambda$ just above $\lambda_*=(e-1+b)^{-1}$. Then $F(1)=\lambda(e-1)<1$ and, until the cap,

$$
F(t)=K+\big(\lambda(e-1+b)-1\big)e^{t-1}\qquad(t\ge1).
$$

The hitting time tends to infinity as $\lambda$ decreases to $\lambda_*$. Even the increment from 1 to 2 tends to zero.

**The revised §3 resolves this objection.** Choose an integer $N$ with $Np(1-b)>1$. If $F(N)\le K$ and no stop has occurred, then at each integer $1\le j\le N$ the displayed strict inequality forces $F(j-1)<\delta$. Otherwise its left side is at most $K-\delta=c$. The unit increments now exceed $c\ge p(1-b)$, a contradiction. Thus by $N$ there has been a stop or $F(N)>K$. In the latter case a stop at any time is impossible, since stopping freezes the path at a value at most $K$. From $N+1$ onward, until a hit, the delayed value exceeds $\delta$ and $F'=F-K\ge F(N)-K>0$. The hit is finite. Only the **sign decision** has the uniform horizon $N$.

## Checks on the exact argument

1. **Tail cost.** Equation (1) of the paper uses the quantile integral for general laws. If $D$ is the bill CDF, the worst $p$ fraction has CDF $\max(0,D-\delta)/p$, including a fractional atom at $T$. Integrating its survival function to the upper bound $T+C$ gives the proposed expression. At $z=bT+C(1+x)$, $x\le t$, the additional mass $1-F(t)$ enters precisely for $x\ge t-1$. This gives the split in Lemma 1. The decreasing function $F(t)-F(x)$ crosses the constant $p$ at most once apart from ties, so minimizing over the length of the final interval is exact. Substituting both offline bills gives $B_\lambda$. The phrase “maximum bill” should be read as an upper bound, which need not be attained.

2. **Record equation and cutoff.** The operator preserves order because $J(s)-J(s-a)$ integrates over a positive interval. The other integral ends at $s-1\le s-a$. Hence the two difference estimates count no positive-length interval twice. The supremum of subsolutions is admissible even before proving continuity, since bounded monotone functions are integrable on compact intervals. The image is Lipschitz. Comparison on successive intervals of length $h/2$ gives uniqueness and continuous dependence. For the cutoff induction, at a contact through the first cap the cost for each retained length exceeds or equals the target, with equality at the active length. Its right derivative in length is $F(s)-F(s-a)-p$, nonnegative at an active $a<1$, including $a=h$. Crossing the lower height $F(s)-p/2$ therefore consumes time at least $pr_j/6$ by the preceding Lipschitz bound. The record comparison gives the next bound even on flats. No claim about contacts after capping is needed.

3. **Branches and converse.** The maximizing length is one for gap below $p$. Above $p$ its delayed endpoint is the unique earlier point at height $F(t)-p$. At equality the length is one for $t\ge1$, while for $t<1$ all lengths in $[t,1]$ tie. The extreme active slopes give the left and right rates there. At $t=1$ the right rate uses the post-unit equation. These conventions matter because a two-sided derivative need not exist. Substitution gives $F+p\lambda$ and $p(1+\lambda)/a$ before 1, then $F-K$, $F-F(t-1)-c$, and $pb\lambda/a$ in the respective cases (8)–(10). For the converse, the envelope computation for the minimum works with right derivatives alone. On intervals with zero right derivative a continuous function is constant. Indeed, subtract a positive multiple of time. A minimum before the right endpoint would contradict the strictly negative right derivative. Apply this also to the negative of the function and let the multiple tend to zero. This justifies $A=B$ without assuming finitely many later switches.

4. **Boundary tests.** The constant continuation in Lemma 4 solves the record equation once condition (1) of the draft holds. For a stop below $K$ the actual differential continuation decreases. If its initial right slope vanishes, the delayed term starts strictly below $\delta$ and increases immediately. If the initial slope is negative, continuity suffices. At $K$ the delayed value is at least $\delta$, giving the constant equal-cost continuation. At a hit of one each applicable outgoing rate is positive. For a hit at $r\ge1$ with delayed value exactly $\delta$, the strictly increasing past makes (8) applicable immediately afterwards. An inverse branch uses a point strictly in the known past and the earlier positive rates give a locally Lipschitz inverse. These checks justify deciding at the boundary. The artificially frozen rejected paths need not obey the differential equations after rejection.

5. **Root, ties and optimality.** At $\lambda=0$ the record path is zero. At $\lambda=1$, failing to hit by time 1 would give $A(1)=p$ despite continuity making the integrand strictly smaller than $p$ near 1. Thus the continuous residual $F_\lambda(N)-K$ changes sign and is strictly increasing. Exact equality must return the root or collapse the bracket. For example $\delta=0$ and $b=3-e$ give $\lambda_*=1/2$, the first midpoint. Waiting only for a strict failure there would never terminate. For optimality take a sufficiently small positive level $\eta<pb(\lambda-\mu)$ of $H-F$ if the competing CDF $H$ ever exceeds $F$. At first attainment the loss in $G$ is at most $\eta(t-1)_+$, below the margin between the two targets. If $H\le F$, the lower bound $-c(t-1)$ eventually exceeds every strictly smaller target because $b>0$. This comparison allows arbitrarily many early crossings. The remaining mass $1-K=bp\lambda$ also reproduces $\alpha$ in the paper's equation (40).

## Fixed-step counterexample

I checked both assignments of the grid point $t=1$ at $\delta=0$. Let $m=100$ if the next step uses the post-unit equation, and $m=101$ if the pre-unit equation is used once more. Up to an earlier rejection, the first phase ends at $\lambda((101/100)^m-1)$. Subsequent updates multiply the difference from $K$ by $101/100$. A negative difference gives a decrease and a positive one eventually gives overshoot. Earlier overshoot already implies a positive sign. The limiting parameter is therefore

$$
\lambda_m=\frac{1}{(101/100)^m-1+b}.
$$

Integrating $1/x$ over $[1,101/100]$ puts $\log(101/100)$ strictly between $1/101$ and $1/100$. Hence $\lambda_{101}<\lambda_*<\lambda_{100}$. For a tie-free instance take $b=1/2$. The denominator $101^m-100^m/2$ of $100^m/(101^m-100^m/2)$ is odd, exceeds one and is coprime to ten. No dyadic midpoint equals either grid root. This refutes fixed-mesh convergence even with exact arithmetic. A simultaneous mesh limit and the [companion notebook's separate residual](https://github.com/lkhml/Risk-Sensitive-Peak-Aware-Energy-Scheduling/blob/8a720ca95531ebf666423bb2e5a20f68e3761f80/solve_dde.nb#L211-L245) remain outside this argument.

## Lean specification

I read `BQuestion.lean` independently of the developing proof. `Law` encodes the stated finite-time CDF class. Monotonicity and the zero extension imply nonnegativity. For the integrands used by `risk`, `SumTo` and `area` give the lower integral because these functions are monotone and vanish below zero. `billCDF` accounts for purchase and nonpurchase, and `risk` uses the equivalent tail-CDF formula. The equivalence with the paper's quantile definition is a mathematical identification here. `Best` correctly expresses attainment and excludes every smaller competitive bound without taking a supremum in the reals over possibly unbounded ratios.

`SystemAt` uses the right-hand convention just checked. Strict increase in `Shot` makes the inverse witnesses unique. `live` and `stop` encode the first boundary event. `ExactClaim` requires such a trial for every interior parameter, classifies every trial, supplies an optimal equal-cost law for every price scale, and requires the bracket property for any selection of terminal signals. `Run` collapses both endpoints on equality. The terminal residual can differ in magnitude from the horizon residual, but the signs agree. This is an appropriate specification of exact bisection with the boundary and tie conventions stated above.

The specification does not itself demand a uniform horizon, continuation beyond rejection, uniqueness of the entire trial path, or a grid theorem. In particular the link between the boundary tests and later strict failures is a separate argument in the text. No Lean build, axiom check or kernel replay was part of this review.

## Versions examined

The SHA-256 digests identify the reviewed drafts.

- Initial `proof.md`, with the time-bound objection, `3305d7ec19984c9f96b8a562a2332ca5bbe37adfc80849afe45b3951e9612932`
- Revised `proof.md`, with the correction checked above, `0b2d69f703595979fe9802fd36e6783afd72759791cccc7958254a1d5a6999d8`
- `BQuestion.lean`, `d32bca8aa4d5c2ca81dd90b1ac532a433705a614c5c9cab4ee446b7456f4675b`

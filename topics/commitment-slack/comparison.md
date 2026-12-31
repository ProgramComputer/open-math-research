# Unit slack in the immediate-commitment problem

This is an independent, agent-assisted specification of the target for [issue #1002](https://github.com/ProgramComputer/open-math-research/issues/1002). I read the paper and wrote [AdmissionClaim.lean](lean/AdmissionClaim.lean) without consulting the proposed proof. The file defines propositions. It contains no proof or report of a successful build.

## Source and conjectured value

Samin Jamalabadi, Chris Schwiegelshohn and Uwe Schwiegelshohn, [*Commitment and Slack for Online Load Maximization*](https://doi.org/10.1145/3350755.3400271), SPAA 2020, pp. 339–348. The links below use the page numbers in the authors’ ten-page PDF. The proceedings page numbers follow the [publisher’s metadata](https://api.crossref.org/works/10.1145/3350755.3400271).

The [unnumbered conjecture in §1.1, p. 340](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=2) asks whether the deterministic lower bound $c(\varepsilon,m)$ is optimal for every positive integer $m$ and every $0<\varepsilon\le 1$. The target here concerns optimality. A stronger lower bound would leave the lower-bound inequality in Theorem 1 intact.

At $\varepsilon=1$, the last interval in the partition in [§2, p. 342](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=4) contains the right endpoint, so $k=m$. Equation (4) gives $f_m(1,m)=2$. The only index in (5) is then $q=m$, and the denominator sum is empty. Thus (5), equivalently the expression in [§3, Theorem 1, p. 342](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=4), gives

$$
c(1,m)=\frac{1+m f_m(1,m)}{m}=2+\frac1m.
$$

## How the specification models a schedule

- **Input.** [Section 2, equation (3), p. 341](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=3) gives the release time, processing time and deadline of each job. The predicate `Legal` requires $r\ge 0$, $p>0$ and $d\ge r+2p$. The deadline may have extra slack. All times and processing lengths are real. Nonnegative releases and positive lengths restrict the witnesses to an ordinary subclass even if a wider input domain is allowed.
- **Order.** A finite list records submissions by nondecreasing release time, with equal-time jobs submitted in list order. The [proof of Theorem 1, phases 1–3, p. 342](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=4) makes subsequent submissions at one time conditional on earlier decisions at that time. The target `LowerBound` additionally requires **strictly increasing** releases in each witness. The algorithm must handle the full domain in `Legal`.
- **Allocation.** In [§1, pp. 339–340](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=1), immediate commitment includes both start time and machine. In `Feasible`, projecting the list of entries onto jobs recovers the input exactly, including repeated jobs. Each occurrence is rejected or given a single machine in `Fin m` and a real start $a$. The predicate `Fits` places the entire processing interval $[a,a+p)$ in the release-to-deadline window. The predicate `Compatible` allows either execution order on a common machine and permits touching endpoints. Distinct machines may run concurrently. This represents general nonpreemptive identical-machine schedules with arbitrary idle time.
- **Online information.** A deterministic rule produces one schedule for each prefix. The field `Algorithm.committed` requires the schedule after any legal extension to begin with that same list of entries. In particular, the run on the first $i$ submissions determines decision $i$ on every continuation. Conversely, taking the last output on each nonempty prefix as the next decision recovers the whole run by prefix preservation and the length equality in `Feasible`. No bound on memory or computation is assumed. Outputs on illegal inputs are immaterial.
- **Objective.** As in [§2, p. 341](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=3), `load` sums processing times of accepted jobs. An offline schedule satisfies the same feasibility constraints and can use the full input. For a fixed finite input only finitely many accepted subsets exist, and rejecting everything is feasible. Thus a maximum load exists even with continuous start times. Bounding all feasible offline loads is equivalent to bounding that maximum. A single feasible offline witness above a claimed bound suffices to contradict it.

## Why the stronger target excludes even an infimum

For a fixed $m\ge576$, let $S_m$ contain every $c\ge0$ for which some deterministic algorithm $A$ and some real constant $B$ satisfy

$$
\mathrm{OPT}(x)\le c\cdot \mathrm{load}(A(x))+B
$$

on every legal finite input $x$. This is the quantifier order in `Competitive` with the choice of $A$ made outside the predicate. The constant may depend on $m$, $A$ and $c$, but must be fixed before $x$. The paper’s multiplicative comparison in [§1, p. 339](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=1) corresponds to $B=0$. The inequality formulation also handles runs of zero load.

If `LowerBound` holds, then any supposed $c\in S_m$ below $1151/575$ gives a contradiction. Choose its $A$ and $B$. The witness in `LowerBound` has a feasible offline load strictly greater than the displayed right-hand side. Consequently $1151/575$ is a lower bound for $S_m$ and for its subset of purely multiplicative guarantees. For either set, if nonempty, its infimum is at least that lower bound. An empty set offers no finite competitive guarantee. In either case

$$
2+\frac1m\le 2+\frac1{576}<2+\frac1{575}=\frac{1151}{575}.
$$

Hence the conjectured value is separated from all achievable ratios by a positive gap. The explicit proposition `UnitSlackRefutation` records failure at the specific proposed ratio. That proposition alone would leave open the possibility of an unattained infimum. The uniform gap supplied by `LowerBound` rules out that possibility as well. The target gives no matching upper bound, and makes no assertion for smaller machine counts, other slack values or randomized algorithms.

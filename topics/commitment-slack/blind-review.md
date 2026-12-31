# Independent blind review of the unit-slack lower bound

31 December 2026 · Agent-assisted review

I reviewed the anonymous manuscript *Online load maximization with immediate commitment at unit slack* against the cited primary sources. I recorded the mathematical verdict before inspecting any Lean file. I took no part in the argument's development, and I received no prior verdict.

## Mathematical verdict

**Pass. The argument disproves the universal optimality conjecture.** The conjecture concerns every parameter pair, so a strict improvement at even one pair suffices. The proof gives a uniform deterministic lower bound of $1151/575$ at $\varepsilon=1$ that exceeds the conjectured value for every $m\ge576$. It excludes all smaller ratios even with an input-independent additive constant. Thus it also separates the infimum of achievable ratios from the conjectured value. At $m=575$ the two numbers agree. The proof leaves the exact optimum undetermined and makes no claim about randomized policies against oblivious adversaries.

### Source and model

Jamalabadi, C. Schwiegelshohn and U. Schwiegelshohn state the conjecture in [SPAA 2020, §1.1, p. 340](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=2), [DOI 10.1145/3350755.3400271](https://doi.org/10.1145/3350755.3400271). Their abstract and §§1–2 require irreversible allocation on arrival to identical nonpreemptive machines, with objective equal to total accepted processing time. They distinguish a committed placement from immediate notification of acceptance. Their own §3 adversary uses the chosen start and can end an input after observing a decision. Comparing continuations of different lengths therefore respects their information model. Equation (3) is an inequality, which permits the initial jobs to have more slack than the later jobs. Equations (4)–(7) place unit slack at the included endpoint with $k=m$ and $f_m=2$. Substituting into Theorem 1 gives $(2m+1)/m$.

I also checked [Goldwasser and Kerbikov, §§1.1 and 3.3, Theorem 5](https://cs.slu.edu/~goldwasser/publications/JOS2003b.pdf#page=9). The cited single-machine result concerns integer input data and immediate notification. The manuscript uses it for background only.

### Independent reconstruction

1. A legal initial start satisfies $0<s\le6T$. There is exactly one index $j$ with $s<jT\le s+T$, including $j=7$ for $s=6T$. A job ending at $jT$ occupies its machine immediately to the left of $jT$. A job starting there does not. Thus the $q_j$ partition the accepted initial reservations.
2. To make the choices explicit, use releases $i/(m+1)$ for the initial jobs and $tT+1+i/(2m+1)$ within a test, with indices starting at one. At each test step let $L$ be the maximum of $jT-1$ and the starts of the reservations that must remain active immediately before $y$. Use $x=(L+y)/2$. The strict inequality $L<y$ survives every finite step. The deadlines and lengths satisfy $d=r+2p<(2j-t)T$ and $hT-3<p<hT$. In particular $p>1$.
3. Every previously required interval still covers a left neighborhood of $x$. If the new start $s$ is below $x$, then $s+p\ge r+p=x$ and the common point can move to $x$. If $s=x$, the common point must stay at $y$ and can do so since $y-x<1<p$. A rejection leaves the requirement unchanged. Finitely many intervals covering a left neighborhood of the same point share a nonempty interval. This forces distinct machines and gives the bound $m-q_j$ on new acceptances.
4. Offline, sort the two centers of a pair as $x_1\le x_2$. The intervals $[r_1,x_1)$ and $[x_2,2x_2-r_2)$ are feasible even for equal centers or reversed release order. Pairing all $2m$ jobs uses $m$ machines. I reconstructed each test window and checked its separation from the preceding test and from the free interval for the initial jobs. Row 5 uses $[1,T+1)$, whose right endpoint precedes every test release. The deadline $7T$ applies only to the initial jobs.
5. Fixing a deterministic policy makes each adaptive continuation a finite input. All six share the same initial decisions. The weights sum to 143. Each target incurs weighted loss 72 per unit of reserved length. The weighted test count is 263 and the weighted sum of the spans is 504. The resulting online upper bound is $(504m+71A)T\le575mT$. All jobs fit offline, giving weighted load greater than $1151mT-1578m$. Subtracting $\rho$ times the online bound and $143B$ leaves a positive amount once $(1151-575\rho)mT>1578m+143B$. Such a scale exists for every $\rho$ in the theorem, and positivity of the weighted sum forces a violating input.

The accompanying [independent arithmetic check](check.py) runs with Python 3 and no third-party packages. Run `python3 check.py` with assertions enabled. It passed. It uses affine window endpoints for all $T>4$, reconstructs the targets from these endpoints, and maximizes the linear online bound over the vertices of the simplex of normalized counts. It checks the table and arithmetic only. Steps 1–4 above supply the scheduling argument.

## Readability and notation

**Pass for a graduate reader.** I read the source and inspected all four rendered pages. Equations and Table 1 were legible. The initial example at $6T$, the treatment of the extreme legal start, and the explanation of row 5 address the boundary cases most likely to cause confusion. The roadmap separates the local overlap argument from the global use of the weights. The notation is introduced in order and the calculation of the additive loss is traceable.

I found no substantive gap. Two optional improvements would make the construction easier to reproduce.

- Explain how to recover the weights from the table. If all target costs equal $C$, targets 2, 4 and 6 force row weights $C/2,C/2,C/3$ for rows 2, 4 and 6. Targets 1, 3 and 5 then give $C/6,5C/18,5C/24$ for rows 1, 3 and 5. Target 7 duplicates target 2. Choosing $C=72$ clears the denominators.
- In the motivation for the weights, describe the comparison as one of leading coefficients in $T$. This helps distinguish the provisional calculation from the finite-scale bound that includes the loss of less than three units per test job.

## Separate review of the Lean specification

After the mathematical verdict, I read `AdmissionClaim.lean`. **The two target propositions express the stated claims.**

- `Legal` uses real times, nonnegative releases, positive lengths, unit slack as an inequality and nondecreasing release order. `LowerBound` additionally requires strict order on its witness. No distinction between simultaneous and sequential processing of tied arrivals is needed for these witnesses. Even a policy defined only on strictly ordered lists extends to the stated domain by retaining its decisions up to the first tie and rejecting from the second job at that tie onward.
- `Feasible` fixes the occurrence list by projection. Together with `Fits` and `Compatible`, this gives one rejection or uninterrupted placement per job, with arbitrary execution order and endpoint contact permitted on each machine. A placement uses an element of `Fin m`. `load` counts processing time exactly once per accepted occurrence.
- `Algorithm.committed` together with feasibility fixes every decision, including machine and start, on each common legal prefix. A deterministic policy induces such a run function by recording its decisions. No bound on computing power is built in.
- Quantifying over every feasible schedule in `Competitive` is equivalent to using the offline optimum. The rejected-all schedule is feasible and the set of possible loads is contained in the finite set of subset sums. In particular a single feasible witness in `LowerBound` suffices. The additive constant is independent of the input.
- `LowerBound` includes every real ratio in the asserted range and every real additive constant. `UnitSlackRefutation` specializes the ratio to $2+1/m$ with real division. Deriving that expression from the paper's parameter recursion and interpreting it as a refutation of the universal conjecture are the source comparison above.

## Separate review of the Lean proof sources

31 December 2026 · Agent-assisted review after the blind verdict

**Pass on coverage.** I read all eleven supplied Lean files. The implementation's `AdmissionClaim.lean` is byte-for-byte identical to the specification I reviewed separately. `Joint.lean` defines `AdmissionClaim.Claim` as the conjunction of `LowerBound` and `UnitSlackRefutation`. In `Resolution.lean`, `AdmissionClaim.resolution` proves this conjunction using `AdmissionClaim.lower` and `AdmissionClaim.refute`. It requires no extra premise about a family of inputs, a policy, or a numerical certificate.

1. `Start.lean` extends a strictly ordered legal stream by one job and extracts exactly one new decision from feasibility and prefix commitment. `Count.lean` uses the paper's left-hand occupancy convention, proves the machine bound by deleting occupied machines from a finite set, and finds a point slightly earlier with at least as much occupancy.
2. `Arrival.lean` constructs a job from its release and center. It handles rejection, acceptance before the center, and acceptance at the latest feasible start. The load increment is bounded by the nominal length times the increase in occupancy. `TestWindow.lean` sums this inequality two arrivals at a time. `Offline.lean` constructs the common initial group and books each pair on a fresh machine, comparing $r+p$ for the two jobs. These are exactly the centers of the jobs constructed in `advance`.
3. `Frame.lean` joins actual offline schedules in disjoint windows and uses commitment to preserve lower bounds on occupancy at each target. `Charges.lean` shows each accepted initial job contributes to at least one target. This one-sided inequality suffices because a larger occupancy only decreases the online upper bound. The non-strict offline load estimate also suffices because the scale is chosen with strict slack.
4. `Weights.lean` instantiates all six rows of Table 1 from one common seed. The linear arithmetic combines their bounds with the two initial load inequalities. `Resolution.lean` chooses $T$ to contradict the resulting bound for any fixed $B$ and $0\le c<1151/575$. It then proves the strict comparison for $2+1/m$ at every $m\ge576$ and applies the witness against the proposed competitive guarantee.

The formal statements cover the scheduling construction and the quantitative disproof at unit slack. They specialize the published expression to $2+1/m$ directly. The identification of that expression with the cited endpoint of the general recursion is the short source comparison above. Neither the recursion at other slack values nor the optimal ratio is claimed as a formal result. I found no scope objection.

I performed a source review only. I found no placeholder proof or added axiom in the supplied modules. The build, printed axiom report, exported statement comparison and independent kernel replay require separate verification.

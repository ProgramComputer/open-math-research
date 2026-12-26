# When does a square give the sharp cell-average bound?

**Partial theorem, 26 December 2026 UTC.** In [Cui, Ding and Wu's Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), a single square attains the optimum for every total degree and every $|\theta|\ge3/5$ in the allowed interval $[-1,1]$. The proof constructs a positive integration rule on the square. The general case remains open in [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726).

**All sufficiently large total degrees, uniformly in the directional weights.** Write $n=\lfloor k/2\rfloor$. For odd $n$, the [near-equality analysis](central/odd-close/near.md) and the unequal-weight argument below together exclude a first loss of positivity along every sequence with $n\to\infty$. See the [independent review](central/odd-close/review/review.md). Combining this with the even case leaves only finitely many degrees. The proof gives no explicit upper bound on the last degree still to check.

For every sufficiently large even half degree, [the modified rule gives the square bound](central/even-axis/limit.md) for **all** directional weights. The [axis estimates](central/even-axis/horizontal.md) handle two nearly canceling oscillations. The [interior estimates](central/even-axis/localize.md) reduce any other failure to the same radial tests as in odd half degrees. There is no explicit cutoff. See the [independent review and reproduction instructions](central/even-axis/review/README.md).

For any fixed $\eta>0$, [the unequal-weight proof](central/aniso-odd/odd.md) covers all sufficiently large odd half degrees $n=\lfloor k/2\rfloor$ with $|\theta|\ge\eta$. Its [radial bound](central/aniso-odd/radial.md) uses a [numerical certificate](central/aniso-odd/certificate.md) with explicit error assumptions. See the [independent review and reproduction instructions](central/aniso-odd/review/review.md). The threshold here may depend on $\eta$.

For even $n\ge4$ a different choice of the [auxiliary polynomial](central/effective-even/horizontal.md) excludes every obstruction on the [horizontal](central/effective-even/finite.md) and [vertical](central/effective-even/vertical-finite.md) axes. The [independent review](central/effective-even/review/README.md) includes the analytic estimates and the two integer calculations. This reduces the remaining even cases to points off the axes for that choice.

The [odd half-degree certificate](central/odd-exchange/exchange.md) covers all weights in each pair of total degrees $4m-2,4m-1$ for $9\le m\le16$. It extends the full range through degree 35, then covers alternate pairs through degree 63. See the [independent review and exact comparisons](central/odd-exchange/review/README.md).

The earlier [finite certificate](central/axis/finite/README.md) covers total degrees 34 and 35 at equal weights and in a neighborhood of them. It also bounds the two scaled distances of any interior obstruction in the odd, equal-weight deformation.

[The continuous certificate](central/continuous/continuous.md) covers every directional weight in total degrees 10–33. In degrees 8 and 9 it covers $0<|\theta|<1$. See the [independent review](central/continuous/review.md) and its second residual calculation. The certificate uses Python and NumPy.

**Formal verification — ⬜ None.** This is a written proof with [independent agent-assisted review](strip-review.md). The review identified an earlier normalization error. The corrected proof passed review. ProgramComputer used OpenAI Codex for research, writing and checks. No priority claim.

The [central cases](central/README.md) include open intervals around equal weights for both total degrees $2n,2n+1$ when $n$ is odd and $5\le n\le15$. The [asymptotic result](central/axis/README.md) covers all sufficiently large odd half degrees at equal weights and in a separate neighborhood for each such degree. The proof also explains a [failure of one proposed integration rule](central/axis-even/axis.md) at $n=74$. This is a limitation of that construction. A [modified rule](central/bend/bend.md) gives positive weights at this same parameter.

## The question

On $[-1,1]^2$, let $C$ be area average. Let $X$ and $Y$ be the averages over the pairs of opposite edges at constant $x$ and constant $y$, respectively. For nonnegative $p$ of total degree at most $k$, minimize

$$
\frac{C(p)}{(1+\theta)X(p)+(1-\theta)Y(p)}
$$

with value $+\infty$ at zero denominator. Does restricting $p$ to $q^2$ with $\deg q\le\lfloor k/2\rfloor$ leave the minimum unchanged? The restricted optimization is a finite eigenvalue problem. The full optimization includes nonnegative polynomials that need not have a known decomposition into squares of the permitted degree.

The authors use the resulting integration rules to certify time-step restrictions for bound-preserving discretizations of conservation laws. We have not measured any change in solver performance. See the [screening record](screen.md) for provenance, prior results, exclusions and limits of the literature checks. The [journal paper](https://doi.org/10.1137/23M1549365) appeared in 2024. Numbering here refers to the verified 2022 preprint.

## Arguments

* The [uniform result and construction](strip.md) use at most $n(n+2)$ residual nodes for $n=\lfloor k/2\rfloor\ge1$. For $k=1$ the constant square suffices. A [shorter continuity argument](endpoints.md) explains the original idea with a degree-dependent interval. The source already establishes both endpoints and all total degrees through seven.
* The [two obstructions](structural.md) exclude the degree-truncated box preordering and a family of sign-averaged polynomials with at most one negative coefficient, at every anisotropy. See the [independent review](review.md).
* The [radial tests](radial.md) restrict the highest homogeneous part of potential counterexamples and explain why a ray-by-ray proof can fail.

The remaining difficulty is to represent the residual at intermediate directional weights. Some horizontal slices of the proposed critical polynomial may lack enough real zeros for the first construction. Failure of that construction does not disprove the conjecture.

## Reproduction

Use Python 3.10 or later with assertions enabled. The checks need only the standard library. From this directory run

~~~sh
python3 -B check_strip.py
python3 -B verify_supports.py
~~~

Expect Legendre checks through degree 32, summation checks through 512 and `PASS 7 supports and 124 inequalities`. These finite checks test identities and selected constants. The general claims depend on the proofs above.

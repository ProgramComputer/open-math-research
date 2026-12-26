# When does a square give the sharp cell-average bound?

**Proposed proof, 26 December 2026 UTC.** For the remaining total degrees in [Cui, Ding and Wu’s Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), a single square attains the optimum for every directional weight, subject to the [arithmetic assumptions](assembly/audit.md). The [assembled proof and table of ranges](assembly/README.md) explain the common argument, finite checks and both infinite tails. See the [independent assembly review](assembly/review.md) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). Verification remains open.

**🟨 Partial Lean verification.** The [polynomial family theorem](lean/start-rank.md) derives initial nodes from orthogonality and removes the separate rank hypothesis from [continuation](lean/continuation.md). The [open-weight reduction](lean/README.md) derives equality of the original infima and attainment on the whole parameter interval. The [spatial theorem](lean/spatial.md) constructs the continuous family, its moment equations and initial form from the parity optimizer for every $k\ge4$. The [boundary theorem](sides/README.md) now proves that all common zeros in the cell are interior. The [combined reduction](lean/Obstruction.lean) includes the low-degree rules. For the entire total-degree conjecture, the only remaining input is the absence of [an interior common zero with zero divided-difference residual](lean/ObstructionTest.lean) at a half degree $n\ge2$. See the [verification record](lean/verification.md).

**An algebraic alternative.** The [degree recurrence and initial rank theorem](layers/README.md) replace the search for common zeros at a fixed parameter by tests of order at most $n+1$ for $n=\lfloor k/2\rfloor$. The rank condition holds uniformly. At equal weights and odd $n\ge3$, [two proofs](layers/README.md#how-many-layers-are-positive) give positivity of the first new layer and, for an unspecified absolute $c>0$, through $n+\lfloor c n^{1/4}\rfloor$. This leaves a gap to $2n-2$.

**All sufficiently large total degrees, uniformly in the directional weights.** Write $n=\lfloor k/2\rfloor$. For odd $n$, the [near-equality analysis](central/odd-close/near.md) and the unequal-weight argument below together exclude a first loss of positivity along every sequence with $n\to\infty$. See the [independent review](central/odd-close/review/review.md). Combining this with the even case leaves only finitely many degrees. The two explicit cutoffs below make that finite reduction effective under the stated arithmetic assumptions.

**Every odd half-degree from five.** Under the arithmetic assumptions of the certificates, a square attains the optimum at all weights for both total degrees $2n,2n+1$ whenever $n\ge5$ is odd. The [intermediate-order proof](central/odd-exchange/finite-orders/compact/compact.md) joins the [full-square test](central/odd-exchange/full-square/sign.md) to the [large-order bound](central/odd-exchange/odd-transfer/README.md) at $n=8191$. The [independent review of the intermediate orders](central/odd-exchange/finite-orders/review/README.md) covers the two exterior checks, compact sign test and rounding allowances. See the explicit range below for the small orders.

**Even half-degrees from 32 through 254.** The [two-projection test](central/explicit/finite-angle/argument.md) applies in the whole interval of weights. Its [independent review](central/explicit/finite-angle/review/README.md) checks the argument and numerical assumptions. With the smaller cases below this reaches the start of the two-arc test at $n=256$. None of these numerical certificates has been formalized.

**Explicit even cutoff.** For every even $n\ge9460$ and every directional weight, [a single square attains the optimum](central/explicit/angle/README.md). The [angle-dependent comparison](central/explicit/angle/review.md) lowers the earlier [cutoff](central/explicit/integral/README.md) of $2^{20}$ using the same [integral certificate](central/explicit/integral/radial.md). The [independent recheck](central/explicit/angle/report.md) covers the corrected estimates and integer intervals. The integral certificate retains its arithmetic assumptions. The next argument reaches $n=256$.

For every sufficiently large even half degree, [the modified rule gives the square bound](central/even-axis/limit.md) for **all** directional weights. The [axis estimates](central/even-axis/horizontal.md) handle two nearly canceling oscillations. The [interior estimates](central/even-axis/localize.md) reduce any other failure to the same radial tests as in odd half degrees. This earlier construction gave no explicit cutoff. See the [independent review and reproduction instructions](central/even-axis/review/README.md).

For any fixed $\eta>0$, [the unequal-weight proof](central/aniso-odd/odd.md) covers all sufficiently large odd half degrees $n=\lfloor k/2\rfloor$ with $|\theta|\ge\eta$. Its [radial bound](central/aniso-odd/radial.md) uses a [numerical certificate](central/aniso-odd/certificate.md) with explicit error assumptions. See the [independent review and reproduction instructions](central/aniso-odd/review/review.md). The threshold here may depend on $\eta$.

For all even $n\ge256$, the [horizontal exclusion](central/explicit/phase/horizontal.md) removes $0<r\le1/2$ from the modified rule at every positive weight. The [independent review](central/explicit/phase/review/review.md) explains a correction at the first backward step. For even $256\le n\le9458$, [the two-radius bound](central/explicit/outer/outer.md) puts both radii in $(1,220)$. Two [independent interval implementations](central/explicit/outer/review/review.md) checked the mixed costs. The [two-arc sign test](central/explicit/two-arcs/compact.md) establishes positivity throughout this region under its stated arithmetic assumptions. Hence every even $n\ge256$ is covered. The [independent review](central/explicit/two-arcs/review/review.md) and [full check](central/explicit/two-arcs/compact.md#8-completion-of-the-test) include all 4,602 orders, the numerical error budget and a separate check of the logarithms.

For even $n=\lfloor k/2\rfloor$ a [uniform angular bound](central/explicit/README.md) confines large-degree obstructions of the modified continuation to the corners. For $N=n+1\ge9460$ the [sharper bound](central/explicit/sharpen/README.md) puts both radii strictly between 1 and 512. It covers even the part of the path at small weights, where the earlier strip theorem uses a different construction. See the [independent review](central/explicit/review/review.md).

For odd $n=2m-1$ a [uniform angular bound](central/odd-exchange/angular/uniform.md) restricts possible failures of the continuation to a fixed region at every weight. A [certified obstruction](central/odd-exchange/angular/obstruction.md) shows why a direct extension of the finite polynomial test breaks down away from the nodes. See the [independent review](central/odd-exchange/angular/review/README.md). The obstruction does not disprove the conjecture.

**Small degrees.** Every weight is covered for $10\le k\le63$. The following steps use numerical certificates under the error and rounding assumptions in each proof.

* The [continuous certificate](central/continuous/continuous.md) covers $10\le k\le33$. It also covers $k=8,9$ for $0<|\theta|<1$. See the [independent review](central/continuous/review.md).
* The [odd half-degree argument](central/odd-exchange/exchange.md) covers both degrees $2n,2n+1$ for odd $17\le n\le31$. See the [independent comparisons](central/odd-exchange/review/README.md) and the [earlier equal-weight case](central/axis/finite/README.md).
* The [full-square test](central/odd-exchange/full-square/sign.md) covers both total degrees for odd $33\le n\le255$ and every weight. The [review](central/odd-exchange/full-square/review.md) explains the extra interval needed to justify continuation from zero and includes reproduction instructions.
* A new [auxiliary polynomial](central/effective-even/horizontal.md) excludes obstructions on the [horizontal](central/effective-even/finite.md) and [vertical](central/effective-even/vertical-finite.md) axes for every even $n\ge4$. The [interior certificate](central/even-interior/interior.md) completes both degrees $2n,2n+1$ for even $18\le n\le30$. See the reviews of the [axes](central/effective-even/review/README.md) and [interior](central/even-interior/review/review.md).

**The original strip result.** The construction for $|\theta|\ge3/5$ has [independent agent-assisted review](strip-review.md). The review identified an earlier normalization error. The corrected proof passed review. ProgramComputer used OpenAI Codex for research, writing and checks. No priority claim.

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

The original strip argument alone does not represent the residual at every intermediate directional weight. Some horizontal slices of the proposed critical polynomial may lack enough real zeros for the first construction. Failure of that construction does not disprove the conjecture.

## Reproduction

Use Python 3.10 or later with assertions enabled. The checks need only the standard library. From this directory run

~~~sh
python3 -B check_strip.py
python3 -B verify_supports.py
~~~

Expect Legendre checks through degree 32, summation checks through 512 and `PASS 7 supports and 124 inequalities`. These finite checks test identities and selected constants. The general claims depend on the proofs above.

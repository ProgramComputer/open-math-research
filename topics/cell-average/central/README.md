# Positive cubature near equal directional weights

**Current status.** The [proposed proof for all degrees and weights](../assembly/README.md) uses the continuation argument below, with a modified auxiliary polynomial for even half-degrees, under the [arithmetic assumptions](../assembly/audit.md). The [formal reduction](../lean/README.md) is partial. The earlier results below document the development of the constructions.

## Earlier results

**Partial theorem for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20).** For each $n\in\lbrace 5,7,9,11,13,15\rbrace$, some $\epsilon_n>0$ works for all $|\theta|<\epsilon_n$ and both total degrees $k=2n,2n+1$. A single square attains the optimum over nonnegative polynomials. No explicit lower bound on the interval width is proved. See the [original problem, notation and other ranges](../README.md).

**All sufficiently large total degrees, uniformly in the directional weights.** Write $n=\lfloor k/2\rfloor$. For odd $n$, the [near-equality analysis](odd-close/near.md) and the unequal-weight argument below together exclude a first loss of positivity along every sequence with $n\to\infty$. See the [independent review](odd-close/review/review.md). Combining this with the even case leaves only finitely many degrees. The cutoff for odd half-degrees remains ineffective.

**Explicit even cutoff.** For every even $n\ge 2^{20}$ and every directional weight, [a single square attains the optimum](explicit/integral/README.md). The [uniform comparison](explicit/limitgap/README.md) and [sign certificate](explicit/integral/radial.md) use the larger angle first. The [independent review](explicit/integral/review.md) records the arithmetic assumptions and the limits of the result. This leaves a finite gap in the even case.

For every sufficiently large even half degree, [the modified rule gives the square bound](even-axis/limit.md) for **all** directional weights. The [axis estimates](even-axis/horizontal.md) handle two nearly canceling oscillations. The [interior estimates](even-axis/localize.md) reduce any other failure to the same radial tests as in odd half degrees. This earlier construction gave no explicit cutoff. See the [independent review and reproduction instructions](even-axis/review/README.md).

For any fixed $\eta>0$, [the unequal-weight proof](aniso-odd/odd.md) covers all sufficiently large odd half degrees $n=\lfloor k/2\rfloor$ with $|\theta|\ge\eta$. Its [radial bound](aniso-odd/radial.md) uses a [numerical certificate](aniso-odd/certificate.md) with explicit error assumptions. See the [independent review and reproduction instructions](aniso-odd/review/review.md). The threshold here may depend on $\eta$.

**Explicit range.** Every weight is covered for $10\le k\le63$. The following steps use numerical certificates under the error and rounding assumptions in each proof.

* The [continuous certificate](continuous/continuous.md) covers $10\le k\le33$. It also covers $k=8,9$ for $0<|\theta|<1$. See the [independent review](continuous/review.md).
* The [odd half-degree argument](odd-exchange/exchange.md) covers both degrees $2n,2n+1$ for odd $17\le n\le31$. See the [independent comparisons](odd-exchange/review/README.md) and the [earlier equal-weight case](axis/finite/README.md).
* The [full-square test](odd-exchange/full-square/sign.md) covers both total degrees for odd $33\le n\le255$ and every weight. The [review](odd-exchange/full-square/review.md) explains the extra interval needed to justify continuation from zero and includes reproduction instructions.
* A new [auxiliary polynomial](effective-even/horizontal.md) excludes obstructions on the [horizontal](effective-even/finite.md) and [vertical](effective-even/vertical-finite.md) axes for every even $n\ge4$. The [interior certificate](even-interior/interior.md) completes both degrees $2n,2n+1$ for even $18\le n\le30$. See the reviews of the [axes](effective-even/review/README.md) and [interior](even-interior/review/review.md).

**Formal verification — ⬜ None.** ProgramComputer used OpenAI Codex for research, exposition and independent agent-assisted reviews. The proofs include exact computations and numerical certificates with error bounds. No priority claim.

The earlier [corner analysis](axis/README.md) proves the equal-weight case for all sufficiently large odd $n$ and hence a degree-dependent neighborhood of equal weights. It gives no explicit threshold.

## Why is the center different?

Subtract the predicted boundary contribution from the area integral. A positive rule for this difference must put every node on the zeros of every maximizing square root. At equal directional weights and odd $n$, two independent polynomials maximize the boundary ratio. Their common zeros leave no freedom in the rule. Away from equal weights one polynomial drops out. The [perturbation proof](interior.md) supplies many positive rules and describes when the optimizer is unique.

1. [Angular form](angular.md) identifies the maximizing blocks for every $n$ and parameter. It excludes exterior points on the side with greater weight.
2. [The quotient criterion](criterion.md) reduces the odd, equal-weight case to one matrix and proves the six central cases by interval arithmetic. [Review and separate monomial computation](review.md) record a correction to a scalar estimate.
3. [One parity block suffices](odd.md). [Splitting the double maximum](interior.md) proves the open neighborhoods. [Deforming the product rule](deformation.md) turns failure at equal weights into an earlier simultaneous zero of three polynomials. See the [joint review](paths-review.md).
4. [A different continuation from one-sided boundary data](path.md) applies at both parities. It excludes all four sides and isolates one determinant at interior intersections. See the [independent review](path-review.md).
5. [A negative weight at half degree 74](axis-even/axis.md) shows that the last continuation cannot work unchanged. The [second calculation](axis-even/review.md) independently confirms it. This obstruction concerns the chosen auxiliary polynomial. It does not exclude other integration rules.
6. [A modified auxiliary polynomial](bend/bend.md) restores positivity at the same parameter. The [independent review](bend/review.md) checks all 5,550 nodes by a different integration formula.

## Reproduction

Use Python 3.10 or newer with the standard library and assertions enabled. Start here.

~~~sh
python3 -B infinity.py
python3 -B quotient.py
python3 -B audit_monomials.py
python3 -B wall.py
python3 -B axis-even/check_axis.py
python3 -B axis-even/independent_axis.py
~~~

The two scalar checks cover indices 1 through 99. The quotient and independent monomial checks report 25, 49, 81, 121, 169 and 225 positive pivots. The axis checks certify opposite signs across a parameter interval and a negative forced weight at its right end. The proofs explain why these tests suffice for their respective conclusions.

# Blind review of the two-stage history bound

25 December 2026. Independent agent-assisted review. I read the anonymized manuscript and its companion, checked the primary sources and redid the arithmetic before opening the formal proof files.

## Mathematical verdict

**Pass. The result disproves the universal square prediction as stated.** Every maximizing history at order $2m-1$ exceeds $25m^2/24$ for every integer $m\ge256$. A single such order suffices to refute the prediction. The proof supplies a whole range. It does not locate the first failure or determine the least maximizing history exactly.

I checked the [19 May 2012 revision of Ketcheson's note](https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4). The definition takes the **least number of steps** attaining the maximum over step counts. The paragraph beginning “Furthermore” predicts $k_0(2,p)=((p+1)/2)^2$ for odd order. The preceding comparison to implicit methods is a separate assertion. The number of nonzero coefficients is immaterial here.

The manuscript uses the degree bound, order at least $p$, and common absolute monotonicity radius in [the thesis, §2.4 and Definition 4.2.1](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=62). Multiplying (2.17) by $e^{-kz}$ gives the stated order equation. Its constant term is essential, as confirmed by [the author's erratum, item 1](https://github.com/ketch/quarto-site/blob/46dda6148907188784015c68ed546adb857141c4/papers/2009_monotonicity-glms/index.qmd#L14-L18). Adjoining zero for an empty positive feasible set cannot change which histories realize a strictly positive global maximum.

## Support and endpoint arguments

I checked the companion's proof of the facts used in Lemma 2. At the minimal admissible spacing the perturbation by the inverse image of $1+y^d$ controls a uniform tail, with only finitely many inequalities left to perturb. The interval argument and domination on the integer grid give a least-degree even contact divisible by $X$. Separation works at the contact degree because adding a large multiple of the contact controls the leading term. The quadrature has more than half that degree in distinct nodes by the squared vanishing polynomial test. Its two-fold sumset therefore has more nodes than the degree. The resulting strict positivity after two applications of the inverse, followed by the test $(X-c)^2F$, excludes spare degrees. These arguments also work at $d=2$. The construction on the positive lags attains a positive radius, and the strict separating test excludes larger radii.

For a fixed history whose supremum equals this radius, the normalized Taylor coefficients lie in a finite simplex. Continuity at the positive radius and passage to a subsequence are sufficient even for an initially unattained supremum. Translating $H$ by a positive integer removes any issue at the origin. The strict signs of $g$ and $Tg$ force all mass into the $j=2$ column. Testing $U^2(P(rx))$ preserves the degree bound and gives the density $ye^{-y}$ by convolution. Thus the endpoint tests apply to **every** maximizing history. They require degree at most $2m-1$ and their common positive scale cancels in the ratio. The companion's Corollary 7 justifies the same lower bounds at implicit order $2m$ by interpolation on the contact roots and compactness at fixed history.

## Quantitative checks

I rederived the squared norms $i+1$ and the neighboring matrix entry $-(i+1)(i+2)$ for multiplication by $y$. The last difference to zero is necessary and is included. I checked the two first-trial sum identities and their difference by exact evaluation at $m=1,\ldots,7$. Both sides are polynomials in $m$ of degree at most six since summing a monomial of degree $j$ in the lag index raises its degree to at most $j+1$. I obtained the second-trial moment lists $(8294,58058)$ and $(32604,211926,1544114)$ directly and checked the quadratic margin after shifting by 256. Its coefficients in descending order are $9152,2520804,58196424$, all positive.

At $m=256$ direct integer sums give the quotients $630988/43922483$ and $7182668/7279$. Their ratio is $78870153281161/1148240413$, strictly between 68,687 and 68,688. The coarse and refined lower bounds 68,267 and 68,688 are consistent.

The sign-change argument gives $m$ simple positive zeros. Division by a root factor realizes each zero as a quotient. With parameter one, [DLMF (18.15.17)](https://dlmf.nist.gov/18.15.E17) gives $\nu=4m+4$. The ratio limit following (18.16.11) for the bound (18.16.10), and (18.16.14) at fixed index one in [§18.16(iv)](https://dlmf.nist.gov/18.16#iv), imply the claimed limit inferior bound. I obtained $-11/16384$ for the five-term truncation of the normalized [Bessel series](https://dlmf.nist.gov/10.2.E2) at $\sqrt{15}$. The remaining alternating tail is negative. This proves the strict comparison with $16/15$.

## Readability

The manuscript is accessible to a graduate reader familiar with polynomial approximation. It explains the two endpoint scales before using quadrature, motivates the basis and both trial sequences, and gives enough arithmetic to reconstruct the bounds. The separate example shows why retaining the exact quotients matters. The distinction between the lag variable and its scaled value is maintained. The argument can be followed without Lean.

One small improvement would make the roadmap's word “optimizes” explicit. For the roots $a$ write $q_a=L_m/(y-a)$. Evaluation at the roots proves independence. For $a\ne b$, orthogonality gives $\mathcal E(yq_aq_b)=a\mathcal E(q_aq_b)=b\mathcal E(q_aq_b)$. Hence both cross terms vanish, and every quotient in this basis is a weighted average of the roots. Alternatively the roadmap could say “sharpens.” The stated corollary needs only the attained endpoint values, so this is an exposition suggestion. I found no mathematical gap.

## Lean scope after the mathematical review

The separate specification in `SQuestion.lean` matches the question. In `KPolynomial.lean`, `Threshold.PolyFeasible` uses lag $i+1$ for an index in `Fin k`, degree at most two when specialized, all derivative orders including zero on $(-r,0]$, and the coefficient equations through $p$, including consistency. These are the coefficients of the unshifted thesis equation. `polyR` takes the supremum over common positive radii with zero adjoined. The universal comparison in `optimalHistories` ranges over all positive history lengths. `IsLeast` includes membership, so the statement cannot hold by an empty-set convention.

In `SResolution.lean`, `Threshold.history_obstruction : Threshold.HistoryObstruction` asserts existence of the least maximizing $k$ and $25m^2<24k$ for every natural $m\ge256$, together with the negation of the square prediction quantified over all positive $m$. This suffices also for all other maximizing lengths by minimality. The contradiction uses $m=256$. I traced the transfers `polyFeasible_iff_lp` and `lp_iff_feasible`, the construction `sharp_grid`, the upper and lower feasibility arguments, and the fixed-history and endpoint steps. Fixed-history attainment uses a strict separator and continuity in Lean. The elimination of the lower stage columns gives the needed positivity of the double moment in `SharpGrid.two_rule`. The recurrence and quadratic forms derive the two tests algebraically without assuming analytic integral identities. The proof places no quadrature or attainment hypothesis on the final statement.

The formal statement covers the entire disproof and Theorem 1. The sharper bound 68,688 at order 511, the Laguerre-zero ratio and its asymptotic consequence, and the transfer of least histories to implicit methods are additional paper results. I found no mismatch. This was a source and statement review. I did not compile, inspect a kernel export or replay the proof. Those checks belong in the verification record.

## Editorial response

The final Section 5 includes the basis argument recommended in the readability review. It explains why no other polynomial of the permitted degree gives a quotient outside the interval between the extreme zeros. The verification record separates the exact formal scope from the additional paper consequences.

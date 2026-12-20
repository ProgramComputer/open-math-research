# Agent-assisted blind review of the local–global conjecture

**Verdict.** The proposed proof settles the exact strict-order equivalence in Conjecture 1 for every real $\beta\gt0$. I found no substantive mathematical gap. I reviewed the anonymous argument and all thirteen Lean source files independently. Compilation, axiom audit and kernel replay are separate checks.

## Scope

I compared Bansal, Dürr, Thang and Vásquez, [Journal of Scheduling 20, 239–254](https://doi.org/10.1007/s10951-015-0466-5), using the [author text, v5, §§2–3, Conjecture 1, p. 4](https://arxiv.org/pdf/1304.6188v5#page=4), [§5, equation (2), p. 8](https://arxiv.org/pdf/1304.6188v5#page=8) and [§6, Theorems 1–3](https://arxiv.org/pdf/1304.6188v5#page=9). The publisher preview supplies the bibliographic details and objective. The statement and equation numbers here refer to v5.

An optimum placing $j$ before $i$ exists exactly when some $AjBiC$ has no strictly cheaper permutation. This matches the universal order in §2 and the suboptimality tests in §6. A fixed swap need not improve every such schedule. The comparison uses strict cost at every finite start, including zero. A tie at zero fails it even where Lemma 7 prints a weak endpoint inequality. Direct costs agree with equation (2) for positive weights and handle zero weights as well, consistent with the zero-weight job in §6.1. Equal parameters are allowed without artificial tie-breaking.

## Argument checked

- For necessity, a delay of the extra first job costs at least the entire remaining cost. Thus strict improvement forces the first job to stay first. The two-job test covers time zero. If one adopts §5's simplifying distinctness convention, a conflicting duration can be split into two positive distinct durations avoiding both given ones. Choose the second weight first and then the first, each large enough to force that position against the remaining jobs and avoid finitely many weight and ratio ties.
- For $a\gt b$ and $0\lt\beta\lt1$, I recomputed the logarithmic increment derivative and the signs giving $K(s)\le K(y)$. This gives the required inequality separately at every intervening completion. Both endpoint estimates involving $q$ reduce, after clearing positive factors, to $z^\beta(qz+(1+\beta)x)\ge x^\beta((1+\beta)z+qx)$. The stated derivative of $F$ and the tangent bound prove it. Convexity of $f'$ gives the remaining trapezoid comparison.
- The three moving secants have positive arguments and lengths for nonempty $B$, even at $t=0$. Differentiating gives $H'(d)\ge q/(2(y+a))-q/(2Y)\ge0$. Both endpoint products of lengths give the same factor $a(a-b)/(y-t)$ after exponentiation. The resulting estimate (1) leaves a saving at least the strict adjacent saving multiplied by $[f(T)-f(t+b)]/[f(t+a+b)-f(t+b)]\gt0$. The empty block is immediate. No extra weight restriction from Theorem 3 enters.
- For $a\le b$, the middle comparison follows at each completion, and the added saving is $(u-cv)[f(T)-f(t+a+b)]\ge0$. For $a\gt b$ and $\beta\ge1$, rescaling gives the weak bound $ub\ge va$. The two normalized slopes in (3) move in opposite directions. The middle job's increment cancels under $R(z)$, and replacing $R(x)$ by $R(z)$ is justified by nonnegativity of the preceding prefix gain. The empty prefix needs no derivative at zero. The final adjacent saving supplies strictness, including $\beta=1$.

## Lean coverage

In `PowerQuestion.lean`, `Job`, `cost`, `Local` and `Global` encode positive real durations, nonnegative weights, cumulative completion costs, strict comparison, and arbitrary finite surrounding lists with `List.Perm`. Repeated data cause no loss since matching occurrences can be labeled without changing costs. `lift_blocks` preserves the suffix time. `PowerOrder.resolution : Claim` combines `necessary` and `sufficient` over the entire specified domain. I found no missing mathematical hypothesis or unsupported step in this source-level comparison.

One distinction concerns the stronger auxiliary statement. `concave_step` assumes only the comparison at the given start. Its proof constructs either $Bij$ or $iBj$, but its declared conclusion `Improve` asserts existence of a cheaper permutation without naming the alternatives. This distinction does not affect Conjecture 1.

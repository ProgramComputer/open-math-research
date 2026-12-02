# Consecutive coefficient estimates at sizes 251 through 999

For the unweighted permutation enumerator $E_{n,k}$ put $a_{n,p}=[t^p]E_{n,k}(t)/p^n$, $H=\lfloor7\sqrt n/20\rfloor$, and $J=\lfloor\sqrt n/2\rfloor$. Suppose $251\le n\le999$, $2\le k\le n$, $1\le p\le J$ and $1\le q\le H+1$. Exact integer comparisons and the argument below give

$$
-1/1000 < p(a_{n+1,p}-a_{n,p})/a_{n,q} < 67/100.
$$

If $p,q\le H$, the upper bound improves to $57/100$. This checks a consecutive-row estimate needed for the ordered exterior roots. Interlacing of the full polynomials also requires location, ordering and middle-root estimates.

## Reduction to an integer test

Let $F_{n,p}$ be the mean acceptance probability for the cycle loads of a uniform word on $p$ colors at the fixed cutoff $k$. We use three facts. First, $F_{n,q}\ge1/q$ because all single-cycle permutations of the colors accept when $n\ge k$. Second, $0\le F_{n,p}-a_{n,p}\le2n(1-1/p)^n$. Third, the acceptance increment is nonnegative and satisfies

$$
p(F_{n+1,p}-F_{n,p})\le \sum_{j=1}^{p-1}\binom{n}{k-1}(j/p)^{k-1}(1-j/p)^{n+1-k}.
$$

To see the third bound, add one uniform label. Acceptance can increase only if the chosen color lies on a cycle with load $k-1$. The expected number of cycles of $j$ colors is $1/j$. The probability that the new color hits a given such cycle is $j/p$, independently of the old word. Discarding the remaining cycles' acceptance constraints gives the sum. The $p$-color cycle already has load $n$. [Coefficient comparison](../color-acceptance/RepositoryColorCombinatorial.lean) · [Existing Lean grid comparison](../lean/all-aspect-exterior/OriginalIntermediateGridPeak.lean)

For fixed $p$, write $G_n(d)$ for the sum above with $d$ replacing $k-1$. The certificate computes $B=\max_{0\le d\le N}p^N G_N(d)$ at the first size $N$ of each block where $H$ stays constant and $p\le J$. The maximum of $G_n$ is nonincreasing with $n$, by the argument below. Also $n(1-1/r)^n$ decreases when $n+1\ge r$. Thus it suffices to use the first size in each block for the grid, transform errors and lower bound on the denominator. The denominator bound worsens as $q$ increases, so the code takes $q=H+1$ or $q=H$.

At that size put $D=q^N-2Nq(q-1)^N$. The code checks $D>0$ and uses the following upper bound and lower-error magnitude, respectively,

$$
\frac{(B+2Np(p-1)^N)q^{N+1}}{p^N D},
\qquad
\frac{2(N+1)(p-1)^{N+1}q^{N+1}}{p^N D}.
$$

## Why the maximum decreases

For $p=1$ the grid is empty. Otherwise put $x_j=j/p$, write $b_j(d)$ for its binomial probability at size $n$, and set $r_d=\sum_j x_j b_j(d)/G_n(d)$. All denominators are positive for $0\le d\le n$. The reweighting from $b_j(d)$ to $b_j(d+1)$ is proportional to $x_j/(1-x_j)$, which is increasing in $x_j$. Reweighting by an increasing positive function increases the mean of $x_j$. Indeed, its covariance with $x_j$ is half the expectation of $(X-X')(f(X)-f(X'))\ge0$ for independent copies from the distribution before reweighting. Hence $r_{d-1}\le r_d$.

Pascal's identity gives $G_{n+1}(d)=(1-r_d)G_n(d)+r_{d-1}G_n(d-1)$ at interior degrees. The two nonnegative coefficients sum to at most one. At the two endpoints there is only one term, with multiplier at most one. This proves the assertion.

## Verification

**🟩 Full · Lean 4 for the coefficient estimate above.** The [formal statement](OriginalFiniteIncrements.lean) uses the coefficients of the original permutation enumerators at sizes $n$ and $n+1$. The native build on Lean 4.33.1 reports only `propext`, `Classical.choice` and `Quot.sound` for `RepositoryQuotientAudit.original_finite_relative_step`. The integer certificate `checkedEndpoints` uses no axioms. The [color-word comparison](GridColorIncrement.lean), [grid normalization](GridNormalization.lean), [interval covering](CoveredRanges.lean) and [transfer to every size in a block](GridLaterBudgets.lean) connect the certificate to the theorem.

From this directory, run the following checks. The Lean driver verifies that both generated Lean files exactly match their generators, builds the repository dependencies, checks the axiom reports and invokes the bundled kernel checker. It uses Lean `v4.33.1` at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Put that release’s `lean` and `lake` on the executable path. The full-grid comparison uses python-flint 0.9.0.

```sh
python3 check.py
python3 check_full_grid.py /tmp/finite-increment-grids.jsonl
python3 check-lean.py --plan
python3 -Bu check-lean.py /tmp/finite-increment-lean-project
```

The [84 endpoint records](endpoints.json) give 140 integer comparisons across 8,843 size/rank pairs. They cover 5,877,144 triples $(n,p,k)$ before the choice of denominator rank $q$. The bounds obtained from the endpoint maxima round upwards to $0.609802079$ for near ranks and $0.485189020$ for central ranks. Independent FLINT multiplication checked all 5,877,144 triples and obtained the same extrema. [Build, axiom audit and replay record](verification.md)

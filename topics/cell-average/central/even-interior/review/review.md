# Independent review of the even interior certificate

Agent-assisted open review, 26 December 2026. **Pass for the stated partial result** under the arithmetic assumptions in [Section 4](../interior.md#4-reproducible-certificate). No Lean or Rocq proof.

I compared [Theorem 1](../interior.md) with Cui, Ding and Wu, [Lemma 3.20, p. 16](https://arxiv.org/pdf/2212.05045v1#page=16) and [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The claim covers the total-degree spaces at $k=2n,2n+1$ for $n=18,20,22,24,26,28,30$ and all directional weights. It gives both equality of infima and a nonzero attaining square in these cases. The full conjecture remains open.

## Argument and scope of review

I used the [continuation theorem](../../path.md), [boundary and annihilation lemma](../../bend/bend.md#1-restoring-one-degree-of-freedom), [matrix identity](../../even-axis/matrix.md) and companion [horizontal](../../effective-even/finite.md) and [vertical](../../effective-even/vertical-finite.md) exclusions. The axis certificates have separate checks. My review covers the new step away from both axes and the connection of that step to these results.

**Continuation.** The coefficient in the checker agrees with the [new bend](../../effective-even/horizontal.md). Its value at zero is zero. Its denominators stay positive, so the continuation starts at the original product rule. The finite axis checks include the bound $0\le e<1$ needed on the sides. The auxiliary equation still annihilates all required multiples. Excluding a triple on $0<t<1$ suffices because the continuation argument uses a limiting rule at equal weights. Reflection averaging handles odd total degree. After exchanging coordinates, the authors' boundary functional is $(1+|\theta|)(X+tY)$, giving exactly the stated ratio.

**Projection.** I expanded (1) of the proposed proof without division by either multiplier. Put $Q_U(y)=U_xQ(x,y)$ and $Q_s(y)=Q(s,y)$. At a common zero, $Q_s(r)=0$ and $g(r)=rF$. The Wronskian gives $1+rF\gamma v^2=-\beta V(g)$, so the $Z_N(s)$ terms cancel and

$$
A+XB-FP=p\beta\big(Q_U(r)V(g)-g(r)V(Q_U)+rU(f)V(Q_s)\big).
$$

The bracket is precisely the linear part in the matrix formula. The correction is therefore $p\beta E$. This argument still works when $p\beta=0$. Both formulas for $\Psi$ give the required normalization, including at the switch $t=1/4$. Each correction in (2) vanishes at a common zero. There is no division by the projection $X$ or the blend factor $\lambda$.

**Sampling.** In Lemma 3 the phase traverses $k$ turns with positive speed. Multiplication by the conjugate denominator yields a Laurent polynomial with modes between $-k$ and $k$. A crossing with excessive slope forces two extra distinct zeros between consecutive extrema. The strict normalization prevents a zero at an extremum. Integration of the resulting angle bound and the limit from above give the cosine factor. Applying it successively to both coordinates squares the factor.

I checked the numerator degrees using the recurrence for $P_N Z_j-Z_N P_j$. The degree drops to at most $N-j-1$. The adjacent determinant in the derivative term vanishes when $j=N-1$. Thus clearing the three positive factors leaves degrees at most $2n+8$ and $2n+14$. The bound $d\le M$ gives $d/(N\sqrt t)\le 2M/N=n+2$ in the branch that uses $D$, and $d\ge1$ bounds the reciprocal by $N$. Evenness extends each quarter-circle grid to the entire circle. The margins for all three sample ratios survive binary64 rounding.

**Arithmetic.** The secular function decreases with the proposed positive slope. Convexity of the maximum of affine functions gives monotonicity of the true secant slope, so enclosing the two endpoints encloses the parameter interval. The final sign checks cover the root independently of decisions inside bisection. The $10^{-7}$ allowance exceeds the displacement from the midpoint to either sign test, including rounding. The dyadic splits preserve the switch boundary.

I checked the ball operators, minimum denominator test, Taylor remainder, recurrence defect propagation and final comparisons. In particular the recurrence bounds an isolated defect by linear growth even at the endpoints. Positive prefix sums with at most $2N$ rounding factors fit the inflation in the code. The signed counters fit their types at depth below 31. I inspected the seven successful run summaries, totaling 7,698 accepted parameter intervals and 732,545,419 spatial visits. I did not duplicate that full grid run.

## Corrections during review

An early recurrence evaluated a product of a stored center and an integer before conversion to a ball. The author changed it to an explicit ball multiplication and reran all seven orders. The derivative-only formula now includes division by $d$. The proof now uses the direct bound $d\le M$ in place of a large-order estimate whose stated range excluded these degrees. I found no remaining gap in the interior step.

## Independent checks

Use Python 3.10 or newer with its standard library, and a C++17 compiler supporting the options from Section 4. I used Python 3.13.5 and Apple Clang 21.0.0 on arm64. From this directory run

```sh
python3 -B reconstruct.py
python3 -B sampling.py
```

Both scripts compile the arithmetic definitions from [check.cpp](../check.cpp) with a separate entry point. The checked file after removal of a final blank line has SHA-256 `41c4073f182bac71b825bdc7945d456f5eadc3ad69ae9132476e69abf8d000ad`.

[The reconstruction](reconstruct.py) uses Rodrigues' formula, synthetic division and exact monomial moments. It takes the difference of two successive diagonals of the total-degree product kernel. Endpoint evaluation gives independent contractions for both correction coefficients. For example,

$$
z C_\ast=(\Phi\otimes\mathrm{ev}_1)Q-\Phi(D_n),\qquad
z A_\ast=(\mathrm{ev}_1\otimes\Psi)Q-\rho\Psi(D_n).
$$

For each order the script reports 63 rational inputs and 12 ball comparisons per input. All 5,292 comparisons passed. Samples include the axes, corners, both formulas at the switch and slopes chosen independently of the spectral equation. The script also reports 49 direct determinant comparisons. These integrate both products of divided differences against the original residual by monomial moments. At an arbitrary rational test point one must retain the terms proportional to the node equations and account for the discrepancy in the normalized corner value. The script checks that extended identity exactly.

[The sampling check](sampling.py) confirms the scalar bounds, the two phase-speed estimates and the three comparison margins with rational arithmetic. It also verifies all 14,546 one-dimensional cosine entries using Machin's formula and a degree-36 Taylor enclosure. Both checks printed `PASS`. These comparisons test the implementation. The uniform conclusion uses the interval certificate and the sampling argument in the proof.

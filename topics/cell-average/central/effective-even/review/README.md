# Independent review of the two even half-degree axis exclusions

**Verdict.** Passed after one correction in horizontal Lemma 7. This was an independent agent-assisted mathematical and code review on 26 December 2026. It has no Lean or Rocq coverage.

I checked the [horizontal argument](../horizontal.md), [finite horizontal certificate](../finite.md), [vertical argument](../vertical.md) and [finite vertical certificate](../vertical-finite.md), including the two C++ programs and the symbolic checks. With the single bend parameter in (1) of the horizontal argument, these give the following exclusions for each even half degree $n\ge4$ and $0<t\le1$.

- At $(s,0)$ with $|s|<1$, the three polynomials $q,B_e,W_e$ cannot vanish together.
- At $(0,r)$ with $|r|\le1$, even $q,B_e$ cannot vanish together.

[Cui, Ding and Wu, Conjecture 3.2, Section 3.7, printed page 20](https://arxiv.org/pdf/2212.05045v1#page=20) asks for equality of the optimal ratios and attainment by a square. These exclusions address the total-degree continuation for $k=2n,2n+1$ after orienting the larger face weight along $x$. They leave the off-axis obstruction open. A failure of that construction would itself be insufficient to refute the conjecture.

## Mathematical checks

I used the [endpoint kernel](../../axis-even/axis.md#2-computing-the-axis-polynomial) and the [modified auxiliary polynomial](../../bend/bend.md#1-restoring-one-degree-of-freedom) as inputs. In the [horizontal reduction](../../even-axis/horizontal.md#2-an-exact-pair-of-scalar-tests), inserting the proposed $e$ cancels $K$, $1-6b$ and $z-C_{m-1}$ and gives exactly $\kappa=\rho(1+a)$. At $t=0$, multiplying the secular equation by $z-M$ gives a regular equation whose derivative in $z$ has modulus one at $M$. Hence the level and bend extend analytically there. The bound $e<1$ is checked separately in both finite programs, and follows from $\delta<6$ and $K>4$ in the large-degree range.

For the horizontal estimate I checked the two secular endpoints at $z=M+6$, the integral and harmonic remainder for the interior terms, the Wallis factors, monotonicity, variation and the weighted sums. The upper estimate for $M_A$ increases with $1/\sqrt m$ on $[0,1/16]$, so evaluating it at $m=256$ suffices. The interior secular bound is below $0.663$ even with the denominators reduced to the gaps at $M$. This is also sufficient for vertical (2).

For the complex wave I checked the initial data from the Legendre Wronskian, the two integral errors and the projected energy inequality. The endpoint regularization uses the boundary value $2\mathrm i/\pi$ of $(1-s^2)L_N'(s)$. The degree recurrence is only needed at $j\ge1$, and the sum temporarily removes the term at zero. The resulting boundary differences and the restored $w_0$ term fit the stated bounds. In the short-angle case the phases of each paired group add to the same odd multiple of $\pi$ after the indicated shifts. Rotation turns the error from $\eta_j-1$ into a real error with the extra factor $|\sin X|$ required by (10).

I found an incorrect numerator in the initial version of horizontal Lemma 7. From the adjacent coefficient ratio one gets

$$
1-\frac{B_{j-1}}{A_j}
=1-\frac{2j(z-C_j)}{(2j+1)(z-C_{j-1})}
=\frac1{2j+1}+\frac{4j-1+1/(2j+1)}{z-C_{j-1}}.
$$

The author corrected the formula and added a symbolic test. The corrected numerator is positive, increasing and convex on $j\ge1$, and below $4j$. The bound on $g$ and the comparison of the two sine sums still follow. I checked the signs in both linear combinations in Section 5 and the strict margins.

Vertically, the multiplier now depends on $j$ instead of $m-j$. I verified the summation by increments, the prefix indices in (5) and the sign of the eliminated derivative. In the endpoint range, the comparison for $a_{j+1}/a_j$ reduces to the stated positive polynomial. Expanding the increasing and decreasing factors in indicators gives the prefix bound including the last index. Removing that last index separately gives the lower bound on $\beta$. The endpoint losses leave a strictly positive lower bound even on the coefficient of $\rho$. Near zero I checked the integrated cosine estimate, the sign restriction on $\sin\theta$ and the pairing with $b_0$ included. For paired angles with sum above $\pi$, the mean cosine is at least $-\sin(0.029/2)$ by the addition formula. If the sum is at most $\pi$ the mean is nonnegative. The larger coefficient belongs to the smaller angle, whose cosine also has this lower bound. This gives the stated contradiction for $d\le6.1$.

## Certificate checks

I inspected [finite.cpp](../finite.cpp) and [vertical.cpp](../vertical.cpp) for outward rounding, signs of interval products, coefficient normalization, Legendre recurrence truncation, cache lifetime, and complete coverage of both closed parameter halves. I also checked the following points.

- The horizontal code verifies strict signs at ordered samples even after a search involving inconclusive signs. The even polynomial exhausts its possible positive roots in one family of intervals. The odd polynomial has a forced zero at zero and exhausts its possible positive roots in the intervening intervals.
- The recurrence for the mean divided difference starts with $0,1$. Both it and the Legendre recurrence contract the scaled two-component error vector up to one rounding unit per step. This justifies the three column errors used by the horizontal dot products.
- For vertical boxes the first test includes the constant term exactly as an interval and bounds movement by the derivative-wave estimate. In the second test $p=\beta d/\xi_m$ has the sign from $(-1)^j$ in each summand. The program rounds the positive lower bound for $G$ down before comparing with the upper bound for $pP_N$. At $r=1$ the derivative estimate independent of $v$ remains available. The recursion accepts a parameter interval only after both spatial children of every split pass.

The independent [kernel check](kernel.py) solves the product moment equations in the even-even monomial basis over the rationals. It compares the full axis polynomials, the secular sum at the corner, the horizontal correction modulo the axis polynomial and the vertical elimination with its $B_e$ remainder retained. It tests rational levels above $M$ before imposing the secular equation, so the comparisons are exact polynomial identities at those levels. These examples check the algebra. The general argument and coverage come from the proofs and interval programs.

The independent [margin check](margins.py) uses rational Taylor bounds and integer square roots to test the numerical comparisons, including the transition angles, error budgets and final lower bounds. It presumes the analytic reductions and monotonicities checked above.

## Reproduction

I used Python 3.13.5 with SymPy 1.14.0 and Apple Clang 21.0.0 on arm64. From the parent directory of this review, run

~~~sh
python3 -B constants.py
python3 -B review/kernel.py
python3 -B review/margins.py
clang++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -Wall -Wextra finite.cpp -o /tmp/review-horizontal
/tmp/review-horizontal
clang++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all -Wall -Wextra vertical.cpp -o /tmp/review-vertical
/tmp/review-vertical
~~~

The author's symbolic script passed including the corrected lower-sum check. The independent scripts passed all 20 rational reconstructions for $n=4,6,8,10,12$ and both sets of numerical margins. The two C++ runs ended with

~~~text
PASS n=4,6,...,510 with 5047 intervals and 3087165 test points.
PASS n=4 through 510 even in 4633 intervals and 3705064 boxes. Visited 9896074 boxes.
~~~

I repeated both builds and runs with `-O2 -fsanitize=undefined` replacing `-O3 -fsanitize=signed-integer-overflow`. Both complete output logs were byte-for-byte identical to the first runs.

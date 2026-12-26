# Independent review of the even two-projection certificate

Agent-assisted review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). **Pass for the argument and implementation** under [Section 6](../argument.md#6-arithmetic-assumptions-and-implementation), with the index restriction below. The certificate requires successful logs for both charts at each of the 112 orders. No Lean or Rocq verification.

I compared [Theorem 1](../argument.md) with Cui, Ding and Wu, [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) and [Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16). This is the ordinary total-degree case at $k=4m,4m+1$ for $16\le m\le127$ and all directional weights. A nonzero square realizes the infimum, so equality of the two infima follows. This is a partial result.

## Mathematical checks

I used the [continuation argument](../../../path.md), [modified auxiliary polynomial](../../../bend/bend.md) and the previously reviewed [horizontal](../../../effective-even/finite.md) and [vertical](../../../effective-even/vertical-finite.md) exclusions. The bend vanishes at zero and stays below one. Its denominators remain positive. Thus excluding interior triples up to $t<1$ suffices. A limiting rule handles $t=1$, reflection handles the extra odd degree and the authors' boundary scale is $(1+|\theta|)z$. I did not rerun the separate axis certificates.

I checked the lower bound on $Nv$ using the Legendre derivative expansion in the small corner and the derivative energy estimate outside it. In the latter case $.644M+11<.74M$ already at $N=33$. The [projection](../../projection.md) uses only the Wronskian and positive real denominators up to its order-dependent estimates. In particular it applies at $0<t<1/4$ with the stated vertical functional. In the first contraction, the vertical evaluation minus $g(r)J/r$ acts on $D_{n-2}$ by the two-step transfer. In the second, the factor $1+\delta/K_0$ in $X f_0-F X_0$ cancels the coefficient $K_0/\zeta$. The added term vanishes by the second node equation. No division by $p$ or $\beta$ is required.

**Index clarification.** In Lemma 5 the bound on $W_i^\flat$ uses $1\le i<m$. The original phrase $i\ge1$ would include $W_m(1)$, whose denominator $\delta$ vanishes at $w=0$. Only the mixed indices $1\le j=m-i<m$ occur in the test and code. For the horizontal second state the estimate after division by $u$ is at most $1/(2j)+2/(.98N)$ since $N-2j-1=2(m-j)$.

For the first chart the real part of the denominator stays positive along the homotopy. On the imaginary diameter the competing real part has sign $K_0-M<0$. The semicircle excludes a root by the strict modulus bound. The second chart includes zero by the unit-circle comparison, and the positive real roots agree on the overlap. I checked the strip bounds, including the phase separation in $L^2$, and the Fourier tails. The rational bounds below use $|s^2-n/K_0|\le N/K_0$ in $X$.

After eliminating paired sines and clearing the two denominators the separate degree bound $2N+18$ suffices. Both spatial functions are even in the cosine. I checked the phase-speed bounds in the endpoint sectors and the chord estimate in the inner sectors. Two successive phase comparisons suffice since $19/21<.91$. In the weight variable the first correction is $(2Y_j-Y_{j-1}-Y_{j+1})/6$. The tail multiplier from the [difference lemma](../../../odd-exchange/full-square/sign.md#31-a-one-dimensional-interpolation-lemma) is below $3.15$. The two reflected endpoint stencils fit the five-slice buffer.

## Arithmetic and replication

I checked the ball rules, the final pair of spectral signs, recurrence perturbation, the five matrix products, the weight gradient bounds and the final margin comparison. The midpoint bisections remain dyadic. Their last half-width is below $3\cdot10^{-13}$, inside the extra radius. In scalar mode the positive upper bound for each dot product dominates the signed computation by round-to-nearest monotonicity. At most 126 products are accumulated, within the stated rounding budget. For the accelerated version the library error bound remains an explicit assumption. Each downstream monomial contains at most one matrix entry, so the slight midpoint enlargement enters only once.

Use Python 3.10 or newer and Clang with C++20. I used Python 3.13.5 and Apple Clang 21.0.0 on arm64. Run from the parent directory containing [even.cpp](../even.cpp), [plain.py](../plain.py) and [audit.py](../audit.py).

```sh
python3 -B review/bounds.py
python3 -B review/check.py
```

[The rational check](bounds.py) passed for all 112 orders. It uses successive differences of endpoint kernels for the secular terms. The largest $S(0,4.9)$ was approximately $.859119944102$. It checks the strip constants, interpolation and sector bounds independently of the logs.

[The decimal check](check.py) compares a temporary reduced-grid scalar build with 60-digit calculations using the unseparated secular sum, forward recurrences for both Legendre solutions and direct tensor contractions before elimination of the leading terms. At $m=16,37,127$ it sampled both charts, including the spatial and parameter endpoints. All 864 discrepancies were below the computed error radii. The largest discrepancy was $3.26\cdot10^{-14}$ and the largest fraction of the radius was $.000378$. These sample comparisons are diagnostic.

For one entire order I also ran the following in a temporary copy of the source directory.

```sh
python3 -B plain.py > probe.cpp
clang++ -O3 -std=c++20 -ffp-contract=off -fsanitize=signed-integer-overflow -fno-sanitize-recover=all probe.cpp -o probe
./probe 16 16 > probe.log
python3 -B audit.py probe.log 16 16
```

This passed all 404 slices and 27,462,708 points. The printed margins were $.1032907$ and $.1495137$, matching both supplied implementations. I did not independently rerun the full sweep.

## Coverage of the supplied run

I checked the complete accelerated log with the production audit and the independent rational check. To repeat, put the two lines for each order in increasing order of $m$, chart L before S, in a file named `run.log`. From the parent directory run

```sh
python3 -B audit.py run.log
python3 -B review/bounds.py run.log
```

The log covers all 112 orders, 52,658 slices and 47,865,268,422 samples. The second check recomputes the grid sizes and the selected spectral tenths. It ignores the printed margin, enlarges `fourth` and `err` by 0.6% for their three-digit formatting, and extends each printed endpoint by $10^{-7}$. The resulting margins exceeded $.041131$ and $.149360$ for L and S respectively. This check relies on the stated matrix-library assumption for the accelerated run. It checks coverage and the final inequalities from recorded data.

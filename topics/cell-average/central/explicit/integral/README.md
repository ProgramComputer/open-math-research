# An explicit cutoff for even half-degrees

**Partial theorem.** In [Cui, Ding and Wu’s Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), take total degree $k$ with $n=\lfloor k/2\rfloor$ **even** and $n\ge 2^{20}$. For every $-1\le\theta\le1$, the optimum over nonnegative polynomials on the square is attained by one square. This covers $k=2n$ and $2n+1$ for each such $n$. The earlier [asymptotic argument](../../even-axis/limit.md) did not specify a cutoff. This one uses a different auxiliary polynomial and a real projection.

**Formal verification — ⬜ None.** ProgramComputer with OpenAI Codex. Both the [uniform comparison](../limitgap/review.md) and the [sign certificate](review.md) passed independent agent-assisted review. The computation assumes the arithmetic described in [sample accuracy](accuracy.md#3-propagation-through-the-sampled-formula). The theorem gives a sufficient cutoff. We do not claim it is sharp or that the construction is an efficient solver. See [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726) for the current status.

## How the proof fits together

The square bound is an eigenvalue problem. The difficulty is proving the same bound for every nonnegative polynomial. A positive cubature rule for the residual gives exactly that implication. We follow its nodes and weights from a known product rule. The first loss of positivity or collision would force three scalar equations. We show that no such triple exists.

1. Exchange coordinates if needed and use $t=(1-|\theta|)/(1+|\theta|)$. In the notation of [the continuation theorem](../../path.md), $z$ is the extremal quotient on squares. At $t=0$ the product rule suffices. For $0<t\le1$ use the [modified auxiliary polynomial](../../bend/bend.md) with $e$ from [equation (1)](../../effective-even/horizontal.md). The bend is analytic with $e(0)=0$ and $0\le e<2/n<1$. Lemma 2 of the modified construction gives the annihilation and side exclusion. The same interpolation and continuation proof therefore applies.
2. A failure would force a common zero of the maximizing square root, the modified auxiliary polynomial and the integrated determinant. The [horizontal](../../effective-even/horizontal.md) and [vertical](../../effective-even/vertical.md) results exclude both axes. Reflections preserve the zero equations by parity. Work with a possible triple in the positive quadrant.
3. Put $N=n+1$. The [projection](../projection.md) must vanish at the triple. [Localization](../sharpen/README.md) puts both scaled angles in $[1,513]$. Use the larger angle in the row. By the [uniform comparison](../limitgap/README.md), the normalized projection differs from $1+tI/\Lambda(t)$ by less than $.267$.
4. The [sign certificate](radial.md) proves $tI>-.20$ throughout this domain. Since $\Lambda(t)>.358$, the normalized projection is positive. This contradicts step 3. The continuation theorem now supplies the positive rule for the residual at every target weight. Reflection averaging also covers degree $2n+1$.

## Reproducing the sign certificate

Use Python 3.10 or newer, NumPy with binary64 arrays and Clang with C++20 and signed 128-bit integers. Run with assertions enabled. The original run used Python 3.13.5 and NumPy 2.5.5. The full calculation evaluates 679 weight slices in each order. The extended grids have 1,468 row entries and 2,399 column entries. Arrays are processed one slice at a time.

From this folder run

~~~sh
python3 -B certify.py > run.txt
python3 -B review/check.py run.txt
~~~

Expect losses below $.15$ for both orders, approximately $.133269$ and $.035446$. The [recorded run](samples.txt) contains all slice summaries. The second command checks their consistency and the numerical majorants. It does not regenerate the samples.

To replace the library matrix products by explicit ordered sums, run

~~~sh
python3 -B plain.py 3 > direct.txt
python3 -B review/check.py direct.txt
~~~

The [ordered output](direct.txt) passed the checks above and the [stricter test for the odd tail](../../odd-exchange/odd-transfer/review/rational.py). Both losses are below $.134$. The argument `3` sets the thread count for disjoint groups of rows. Expect the same bounds within rounding. The [independent review](review.md#reproduction) also gives 220 sample comparisons using a different fundamental matrix and quadrature rule. With `libm` Bessel functions available run `python3 -B review/samples.py`. The largest observed discrepancy was below $2.70\cdot10^{-6}$.

The review prompted an explicit rounding count for the concatenated dot products. See the [arithmetic record](accuracy.md). Both methods use the same radial formulas and fixed-point transfers.

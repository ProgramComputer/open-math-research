# Comparing the projected weight with its radial limit from half-degree 9460

**Partial theorem.** Let $k$ be the total degree and $n=\lfloor k/2\rfloor$. For every even $n\ge9460$ and every $-1\le\theta\le1$, a single square attains the optimum in [Cui, Ding and Wu, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), with the [quotient of Lemma 3.20 and (3.47)](https://arxiv.org/pdf/2212.05045v1#page=16). This uses the [arithmetic assumptions](../integral/accuracy.md#3-propagation-through-the-sampled-formula) of the earlier radial certificate. The new comparison uses integer intervals.

**⬜ None.** No Lean or Rocq proof. ProgramComputer worked with OpenAI Codex. A [directed agent-assisted review and derivation](review.md) identified four corrections and supplied the integer checker. A [second independent agent-assisted review](report.md) checked the corrected estimates and code. See [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726) for the open orders.

## Why keep the angular dependence?

The previous [explicit cutoff](../integral/README.md) required $n\ge2^{20}$. In its comparison, one term can be expensive when a scaled angle is small and another when the same angle is large. Summing separate global maxima pays both costs. Here we add the errors on a common angular rectangle before taking the maximum. We also recover the leading displacement of the sampling point as a boundary term. The interior boundaries cancel when we sum the cells.

## Proof

Adopt the [earlier construction and continuation](../integral/README.md#how-the-proof-fits-together). Write $t=(1-|\theta|)/(1+|\theta|)$, $N=n+1$, $z=N(N+1)/2+\delta$ for the extremal eigenvalue, and $d=z-tN(N+1)/2$. The product rule applies at $t=0$. The previous theorem handles $N\ge2^{20}$. It remains to consider $0<t\le1$ and odd $9461\le N<2^{20}$.

If continuation fails, the axis exclusions in the earlier argument leave an interior common zero of the two node equations and the weight determinant. The [localization theorem](../sharpen/README.md) and its [small-weight extension](../sharpen/small.md) force both scaled sines strictly between 1 and 512. Since $N\sin(513/N)>512$, the two scaled angles in decreasing order satisfy $1\le b\le a\le513$. At this common zero the [projected test](../projection.md) $Y_N$ in the corresponding order vanishes.

Write $\rho=\delta(z-t)/(d(z-1))$ and use the [radial integral](../limitgap/README.md#1-the-radial-integral) $I$ in the same order. The secular root satisfies $t\le\delta<6$. The [two end terms of the secular equation](review.md#2-why-the-margin-suffices) give $t(1+\rho)/\delta>.3565$. The [comparison](review.md) proves

$$
\left|\frac{Y_N-1-\rho}{\delta}-I\right|<.145.
$$

The estimate has three parts. [Sections 3 and 4](review.md#3-backward-transfer-and-regular-comparison) bound the transfer, terminal states and leading term. [Sections 5 and 6](review.md#5-mixed-column-and-derivative-errors) estimate the mixed terms, preserving the cancellation at the short end of a column and comparing the direct and shifted quadrature rules. [Sections 7 and 8](review.md#7-omitted-ends-and-interval-coverage) include the omitted end intervals and certify the total over the entire triangular angular domain.

The [radial sign certificate](../integral/radial.md) gives $tI>-.20$. Consequently

$$
\frac{tY_N}{\delta}>\frac{t(1+\rho)}{\delta}+tI-.145>.3565-.20-.145=.0115.
$$

This contradicts the vanishing projected test. The [continuation argument](../../path.md) now gives the positive residual rule, including its limit at equal weights. Reflections give the same conclusion for $k=2n+1$ as for $k=2n$. This supplies the lower bound for all nonnegative polynomials. The extremal square attains it.

## Reproduction

Use Python 3.10 or later and Clang with C++20, unsigned 128-bit integers and overflow builtins. Keep assertions enabled. From this folder run

~~~sh
python3 -B constants.py
clang++ -O3 -std=c++20 fixed.cpp -o fixed
./fixed
~~~

Expect the scalar check to print `PASS` with margin `0.0115`. The two interval calculations should accept 97 and 119 rectangles. The largest numerators over $2^{41}$ are 318684518358 and 318112326336. The [checker](fixed.cpp) and [rational margins](constants.py) verify only this comparison. The [radial sample computation](../integral/README.md#reproducing-the-sign-certificate) is separate. On 26 December 2026 we also completed its full ordered-sum run with `plain.py 3`. All 679 weight slices in each order passed, with losses below .134 and .036.

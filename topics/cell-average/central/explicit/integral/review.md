# Independent review of the radial sign certificate

Agent-assisted review on 26 December 2026. **Pass under the stated arithmetic assumptions.** I checked [Proposition 1](radial.md), its [sample error analysis](accuracy.md), the implementation and the completed log from `certify.py`. The conclusion is $tI>-.20$ in the two specified orders on the stated rectangle for $0<t\le1$. Applying the [comparison theorem](../limitgap/README.md) excludes interior triples in this even case for $N\ge2^{20}$. I took the comparison and the earlier localization as inputs. This review gives no conclusion about the remaining finite orders and no Lean or Rocq verification.

## Mathematical checks

- Replacing $1-t$ by $t\lambda$ in the two orders gives the vectors and prefactors in (1). In particular, the angle carrying $t$ is the column angle in the first order and the row angle in the second. At the column endpoint $bL(1)Q_E(1)+2H_E(1)=0$ in both orders. Differentiating the product $L Z_E$ then gives (2), including its sign.
- Backward contraction for the real transfer extends to the stated exponential bound for a complex angle by the Hermitian part of the coefficient matrix. The sector estimates keep $1+w^2$ away from zero relative to $1+|w|^2$. The integral in (2) supplies a factor $-\log y$ near $x=0$. This makes the bound with $1/x$ integrable. For the comparison for small $\lambda$ the two omitted tails together cost less than $.000775$ per parameter. On the retained interval both $J$ and $K$ are at least $e^{-24}$, as needed for the Cauchy disk.
- The disk radii in the angle variables fit even on the first extended stencil. The strip rectangle in the logarithmic variable has height 11 mesh units on either side of the real axis. I verified the product bounds and the resulting interpolation errors. I also checked [the cardinal calculation](../../axis/interior/bessel/cardinal.py) by expanding in ordinary powers and then converting to Bernstein coefficients. The operator norm bound is below $1.979$ and the second-difference constant is below $.347$.
- A cell intersects the ordered region only if its largest row angle is at least its smallest column angle. From this corner one can move at most one mesh step per coordinate to any other corner and at most 16 to any point of the stencil. The masks in [certify.py](certify.py) include these sets. Second differences use the centers of the shortened arrays. The two preceding slices give the full set of weight differences, including the first and last stencils. The angular correction product requires the mixed difference in both directions, which is present. The weight correction costs at most four times its one-dimensional bound. The sample errors incur the tensor norm factor eight.
- At $N=2^{20}$ the normalized error in the comparison is below $.267$ and decreases thereafter. The [all-weight localization](../sharpen/README.md) includes the [small-weight case](../sharpen/small.md) and implies $r>1/2$ here. Thus the angle order agrees with the [projection convention](../projection.md#2-choosing-the-order). The inequality $\sin u\ge u-u^3/6$ at $u=513/N$ and monotonicity in the first quadrant give the required upper limit on both angles. The lower limit follows from $\sin u\le u$. Since $\Lambda(t)>.358$, the resulting lower bound $1-.267-.20/.358$ is positive.

## Numerical checks

For the logistic strip the displacement is bounded by $2\tan(.055)XY<.111XY$. Along the segment from $y$ to 1 the displacement decreases proportionally to the distance of the real point from 1. This preserves the relative bound on $L$ there. I checked the transfer extension, strip majorant, Fourier coefficient estimate and discarded real sums. The latter cost less than $.001112$.

In [state.cpp](state.cpp) the recurrence follows by multiplying the second equation by $1+r\xi$ before matching coefficients. The shifted products round down, while integer divisions truncate toward zero. Both cost at most one unit. In units scaled by $2^{60}$ the largest numerator is bounded by $3(32\cdot.011+1.32+1.32\cdot.011)$ plus rounding, below $5.2$. The scalar majorant for partial sums stays below 6. The coefficient error sum is below $235.13$ units. Contraction in the two opposite directions of propagation gives the claimed global error after accounting for rounded nodes and conversions.

I traced the reversed column indices and both matrix products in [panels.py](panels.py). The two terms absorb the factor $y$ exactly as in (3) of the sample analysis. The profile and floating-point bounds are below $.000904$ and $.000192$ respectively. These bounds depend on the arithmetic model in that analysis, including how dot products are evaluated.

For [plain.py](plain.py) and [plain.cpp](plain.cpp) I checked that each thread takes distinct blocks of eight rows and that the transposed storage supplies the 16 columns at each step. The optional rerun concatenates the two 4101-term products. It needs an allowance of 8203 factors for the dot product and 9000 overall. This change leaves the bound unchanged since $9000/(2^{53}-9000)<10^{-12}$. My full-log check used the original run. I tested the alternate multiplication separately on five exact integer examples.

## Reproduction

Use Python 3.10 or later with assertions enabled. From this directory run the following [rational checks](review/check.py). To check a full log as well, append the path to the saved standard output of `certify.py` or `plain.py`.

~~~sh
python3 -B review/check.py
~~~

The script checks the cardinal and numerical bounds. I also checked all 679 slices per order in the supplied `certify.py` log, with 1468 row and 2399 column entries per slice. The reported losses were $0.13326868894515587$ and $0.03544577957149927$. This checks the order and consistency of the printed summaries. Reproducing the samples requires the full evaluator.

For the [independent numerical comparison](review/samples.py), also install NumPy and use a system with Clang C++20 and the `libm` functions `j0`, `j1`, `y0` and `y1`.

~~~sh
python3 -B review/samples.py
~~~

The test forms a fundamental matrix with columns $v(J_1(cv),J_0(cv))$ and $v(Y_1(cv),Y_0(cv))$, where $Y_j$ denotes the Bessel function of the second kind. It normalizes the matrix at 1 and integrates the original comparison formula by composite Gauss–Legendre quadrature in $x$. The 220 comparisons included both orders, extreme weights, extreme angles and the most negative sampled first-order corner at $(a,b,p)=(3.90625,4,-1/4)$. That corner lies just across the diagonal and is included by the mask. The maximum discrepancy was below $2.7\cdot10^{-6}$. These spot checks can expose implementation errors. The analytic estimates supply the uniform error bound.

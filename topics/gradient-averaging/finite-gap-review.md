# Independent review of the finite-pair separation

Agent-assisted review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. I checked the draft of [finite-gap.md](finite-gap.md) (SHA-256 `2a0f09d004e67ddecf4d4320fbaef44d2b83c3561dc357b0a9f0338539d8a840`) and [check_finite_gap.py](check_finite_gap.py) (`c1a77ad9d4605660633c15e3d6b9c2361b0cd16e6f24f73eb8345eb046e8668e`).

**Verdict.** Pass. The prefix $(3/2,7/4,3/4)$ satisfies the weak inequality in every dimension and violates the primitive inequality in dimension two. This disproves the proposed shortcut. It leaves the averaging implication open. No Lean or Rocq coverage.

## Universal inequality

I expanded the quadratic coefficient matrix directly. With $H$ lower triangular, $H_{ii}=4$ and $H_{ij}=4h_j$ for $j<i$, one has $4y_i=4x_0-\sum_jH_{ij}g_j$. Both the row and column sum vectors of $L$ equal $c=(235,740,1446,1800)$. This cancels all lifted values. Set $A=L^{\mathsf T}H-\mathrm{diag}(c)H$, and let $h'$ be the transpose of row 3 of $H$. For a single scalar coordinate the matrix of $432 E-8\sum L_{ij}I_{ij}$ is $27(h'h'^{\mathsf T}-400e_3e_3^{\mathsf T})-A-A^{\mathsf T}$. I obtained the following entries.

| $i$ | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| 0 | 32 | 12 | $-228$ | 184 |
| 1 | 12 | 19 | $-171$ | 140 |
| 2 | $-228$ | $-171$ | 4755 | $-4356$ |
| 3 | 184 | 140 | $-4356$ | 4032 |

It has zero row sums. Rational symmetric elimination on the leading block gives positive pivots $32,29/2,76164/29$. Thus the block is positive definite. Summing the identity over coordinates proves the weak inequality, with equality forcing constant gradients. Conversely, if all gradients agree the finite slacks vanish by the two orientations of each comparison.

## Realizing the violation

I reconstructed $4x_i=(155,245),(-49,161),(70,63),(40,36)$ from the recurrence. The unlifted values are $4f_i=5015,2105,905,362$. The ordered comparisons $4(f_i-f_j-g_j\cdot(x_i-x_j)-\Vert g_i-g_j\Vert^2/2)$ give the displayed four-by-four matrix. The extra column for the zero minimizer is $(2311,1135,543,0)^{\mathsf T}$ and its row is $(981,12,0,0)$. All are nonnegative, as required by [Taylor, Hendrickx and Glineur, v6, Theorem 4, p. 10](https://arxiv.org/pdf/1502.05666v6#page=10) for smooth convex interpolation.

I obtained $16E=11650$ and $16(E-2\sum h_i I_{3i})=11650-2(6\cdot981+7\cdot12)=-290$. Direct expansion of the primitive inequality (Z) gives the same $-290$. The planar data violate (Z). The weaker-looking (P) alone has positive slack on this particular history. Its **universal** equivalence to (Z) in unrestricted dimension uses the separate translation argument in [prefix-affine.md](prefix-affine.md).

I ran `python3 -B check_finite_gap.py` with Python 3.13.5 and assertions enabled. The script passed with the same two scaled residuals. Its ten basis and pair-sum evaluations determine every coefficient of a homogeneous quadratic in four variables. The interpolation and scaling arguments are mathematical steps outside the integer check.

# Arithmetic audit of the proposed total-degree argument

Independent agent-assisted check, 26 December 2026. I audited the arithmetic chain for Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, total degrees $k\ge8$, with $n=\lfloor k/2\rfloor$. I inspected the sources, checked the indicated logs and reran small consistency checks. I did not repeat the production sweeps, review the entire mathematical reduction or verify a formal proof.

**Verdict.** I found no material arithmetic gap under the stated computational assumptions. The two special function assumptions can be replaced by finite rational checks of the actual inputs on the reference system. The complete ordered radial run eliminates the radial matrix-library assumption. At this audit checkpoint I checked finite even ordered runs for $m=16,\ldots,117$. Until the remaining ten orders have passed, the complete $32\le n\le254$ run still relies on its stated matrix-product error bound.

Paths are relative to the [central directory](../central/README.md). The original audit aliases `small` and `compact` refer to `explicit/finite-angle` and `explicit/two-arcs`, respectively. The supplied `evproj/integral/plain.log` is [direct.txt](../central/explicit/integral/direct.txt). A reported run means that I read a previous review or proof record. A log check means I inspected the supplied log or ran its consistency checker. A log cannot certify how the samples were produced by itself.

| Range or input | Calculation and arithmetic | Evidence and residual dependencies |
|---|---|---|
| $n=4,\ldots,16$ | `continuous/check_continuous.py`, integer enclosures and residuals | `continuous/review.md` reports 101 intervals and 363 identities. NumPy proposes multipliers and secular values only. The corollary states $n\ge5$. Explicitly apply its compact-sphere continuity proof to $n=4$ as well for equality and attainment at both endpoints. |
| Odd $17\le n\le31$ | `odd-exchange/cert.cpp`, binary64 balls with Taylor cosine | `review/replay.txt` there has 16 passes, 3,735 accepted intervals. Its `review/arithmetic.py` passed including Machin bounds for the shared $\pi$ enclosure. |
| Odd $33\le n\le255$ | `odd-exchange/full-square/proof.cpp`, binary64 balls, degree-82 exponential, contractive transfers, positive caps | `audit.py` passed on both `results.txt` and `small.txt`. Minima 0.04501085 and 0.44060618. Same-order positive sums dominate the signed sums. |
| Odd $257\le n\le8189$ | `odd-exchange/finite-orders/outer/{quarter,far}.cpp` and `compact/compact.cpp` with both headers, binary64 and lane-wise square roots | Exterior review reports all modes and 301,523 far intervals. Log coverage passed for 3,967 orders and 200,757 boxes in `compact/compact.log`, minimum 0.0040166375. The logarithm is bounded by a finite geometric-tail formula. The trigonometric values use Taylor polynomials. |
| Odd $n\ge8191$ | `odd-exchange/odd-transfer/profile.cpp`, also `review/integer.cpp`, and `oddshift` at $N\ge2^{28}$ | Integer alternative uses Boost checked 256-bit arithmetic at scale $2^{64}$. The prior review reports 59 exterior and 223 interior leaves. The radial bound is needed with loss below 0.134. I passed `review/rational.py` on the ordered radial log. |
| Even axes | `effective-even/{finite,vertical}.cpp` through 510 and analytic bounds from 512 | Review reports two full sanitizer runs, 5,047 and 4,633 weight intervals. Fixed-point integers determine acceptance. Floating proposals and corrected integer square-root seeds require no special accuracy bound. |
| Even $18\le n\le30$ | `even-interior/check.cpp`, binary64 balls with recurrence defects | `even-interior/review/review.md` reports all seven order summaries, 7,698 accepted intervals and 732,545,419 visits. The reported reconstruction is a separate sample check. |
| Even $32\le n\le254$ | `small/even.cpp` or `plain.py` generating `plain.cpp`, binary64 balls, positive caps and ordered scalar sums | `small/audit.py` passed on `results.txt` for 112 orders and 52,658 slices. Accelerate needs componentwise error at most $10^{-13}\sum\lvert x_i y_i\rvert+10^{-240}$. Scalar logs through $m=117$ passed for 102 orders and 47,508 slices, identical printed summaries to that prefix. |
| Even $256\le n\le9458$ | `explicit/phase/checks.cpp` and `explicit/outer/outer.cpp`, then `compact/compact.cpp` and `states.hpp` | Integer phase and outer reviews report 19 bounds and both sweeps. Corrected square roots have integer checks. Compact grid, constants and completed `full.log` passed, 4,602 orders, 286,604 boxes and 272,554,948,356 padded terms, minimum 0.0098048214. The log check below covers the one library logarithm expression. |
| Even $n\ge9460$ | `explicit/angle/fixed.cpp`, then `explicit/limitgap` from $N\ge2^{20}$ | Integer comparison at scale $2^{41}$ with checked products, exact square-root inequalities and a logarithm majorant. Reported 97 and 119 accepted rectangles. Uses radial bound below. |
| Both large tails | `explicit/integral/{state.cpp,panels.py,certify.py,plain.cpp,plain.py}` | Signed 128-bit intermediates, integer transfers at scale $2^{60}$, binary64 panel operations and ordered sums. `review/check.py` passed on `evproj/integral/plain.log`, 679 slices per order. Losses 0.1332686889451647 and 0.03544577957150073 give the stronger threshold for odd $n$. `samples.txt` is the library run. Preserve the ordered log separately. |

## Checks on the arithmetic

* [Logarithms](../central/explicit/two-arcs/review/log_check.py) builds a probe from the actual `leading` function and its four grids. It includes every pair of boxes, even those excluded by the diagonal filter. For $x=2^k y$ with $1\le y\le2$ use $\log y=2\thinspace \mathrm{atanh}((y-1)/(y+1))$. Outward integer Horner evaluation through degree 39 at scale $2^{90}$ has remaining tail bounded by $18/(8\cdot41\cdot3^{41})$. Apply the same check to $\log2$. All 59,620 distinct binary64 inputs were in $[2,19000]$. The largest enclosed absolute error was at most $1099573673510/2^{90}<9\cdot10^{-16}$, well below $10^{-12}$.
* [Exponentials](exp_check.py) checks the actual `panels.nodes()` outputs and the expression for the positive weight ratio. At $|x|/64\le1$ truncate the positive series at degree 42, allow $2/43!$ for the tail, square six times and invert when needed. Round outwards with integers. All 5,401 logistic nodes were within one fixed-point unit. All 8,202 binary64 coordinate conversions and 679 weight ratios were within $5\cdot10^{-16}$ relatively. I also checked the step-size bounds before truncation in both directions.
* [Roundoff budgets](budgets.py) checks scalar inequalities for the ball padding, Taylor remainders, the gradient of the three even weights, transfer and interpolation losses, and ordered products. A real rotation perturbed in cosine and sine by $r,s$ changes by operator norm $\sqrt{r^2+s^2}$. The surrounding diagonal maps contract. For the quadratic scores the pointwise change on a unit direction is at most $\max(|\Delta a|,|\Delta b|)+|\Delta d|/2$. Taking a minimum preserves this bound. Square-root evaluation at small arguments uses absolute norm stability, so even a lost squared term of size $10^{-300}$ costs at most $10^{-150}$. In interpolation, $e$ and $v+e$ amplify the sample bounds by less than 5 and 6. The combination $e(v'+e')+ve'$ costs at most $5\cdot6+5<36$ times a product perturbation. A switch is handled before interpolation, using one column choice at each index.
* The even ordered product accumulates at most 126 terms. The signed midpoint loop and the positive cap use identical index order, so round-to-nearest symmetry and monotonicity bound the former at each addition. The radius formulas then dominate by induction. In particular $127/(2^{53}-127)<10^{-13}$. In the radial calculation $\Vert U\Vert \le\sqrt{1+4/(49/64)^2}<3$, and a row or terminal vector error bounded by $r=1.415\cdot2\cdot10^{-12}$ costs at most $2r+r^2<7\cdot10^{-12}$ in a projected $E$ entry. Concatenation uses 8,202 products in increasing index order with one thread per output block. Even 9,000 rounding factors give $9000/(2^{53}-9000)<10^{-12}$. Both recorded radial losses permit the estimate $0.134+8(0.004)+0.0001+0.0041+0.004<0.175$.

## Scope and reproduction

Use Python 3.13.5, NumPy 2.5.5 and Apple Clang 21.0.0 on arm64 macOS for the reference checks. From this audit directory run

```sh
python3 -B budgets.py
python3 -B ../central/explicit/two-arcs/review/log_check.py ../central/explicit/two-arcs
python3 -B exp_check.py ../central/explicit/integral
```

The checks require active assertions, deterministic arithmetic and the same special function calls on the same binary inputs as in the production runs. They check only these actual inputs. Repeat them when the implementation or platform changes. The floating-point proofs still assume ordinary IEEE binary64 round-to-nearest with gradual underflow, correctly rounded basic operations and square root, no reassociation or contraction in the finite C++ builds, and matching lane operations. The radial error estimate also allows fused multiply-add. The integer checks require the stated compiler integer semantics and enabled overflow checks where prescribed. As with the underlying proof, these are conventional computational assumptions. There is no Lean or Rocq verification here.

I rebuilt the even compact and ordered finite programs with `clang++ -std=c++20 -O3 -ffp-contract=off`. The code sections from `otool -t` matched the supplied `bench` and `plain` binaries. I saw the expected square-root instructions and scalar logarithm calls and found no fused multiply-add or reciprocal approximations. I also regenerated the ordered source from `plain.py` and compared it byte for byte. The radial sources in the production directory match the audited copies up to a final blank line.

The SHA-256 digests of the logs inspected were

| File | SHA-256 |
|---|---|
| `odd-exchange/finite-orders/compact/compact.log` | `3262283b7e238698cd9a3a8732d4b84cfc6626049bb5c88a0dd63a642527da4c` |
| `compact/full.log` | `33d8173b6fdd500cf29780807c98613d253e842cb9baecfa66a0273c1f7e5f2b` |
| `small/results.txt` | `6d4cf4d7ec24048362765e4c89a4f9da32218fb25ded34225c45a7a412d3820a` |
| `evproj/integral/plain.log` | `e4565ca3b423bd3a5ea60db47cc0c19dbb680b090f79f8541a87a1abdbdcac8a` |

## Completion after the audit

Coordinator's supplement, 26 December 2026 UTC. The reviewer checked through order 117 at the time of the report. The [ordered scalar run](../central/explicit/finite-angle/scalar.txt) is now complete through order 127. All 224 summary lines agree byte for byte with the accelerated log. Both files have SHA-256 `6d4cf4d7ec24048362765e4c89a4f9da32218fb25ded34225c45a7a412d3820a`. The rational reconstructions on this log give conservative margins above $.0411310$ and $.1493603$. Thus we can use the ordered version throughout. The special-function and budget checks above also passed again on the installed files, using the stricter $9\cdot10^{-16}$ test for the logarithm.

To check the summaries from this folder, run

```sh
(
  cd ../central/explicit/finite-angle
  cmp results.txt scalar.txt
  python3 -B audit.py scalar.txt
  python3 -B review/bounds.py scalar.txt
)
(
  cd ../central/explicit/integral
  python3 -B review/check.py direct.txt
  python3 -B ../../odd-exchange/odd-transfer/review/rational.py direct.txt
)
```

The first group must cover 112 orders, 52,658 slices and 47,865,268,422 evaluations. The second must cover 679 slices in each order and pass the $.134$ limit. To regenerate the inputs use the [ordered finite](../central/explicit/finite-angle/argument.md) and [ordered radial](../central/explicit/integral/README.md) instructions. No independent repetition of the entire production calculation is implied by this supplement.

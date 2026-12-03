# Interlacing from the conjugate principal pole

Write $E_{n,k}(t)$ for the strict-excedance enumerator of permutations of $[n]$ whose cycles all have length at least $k$. At fixed $k$, the Lean theorems give simple negative roots and strict interlacing for $E_{n,k}/t$ and $E_{n+1,k}/t$, and weak interlacing for the original two polynomials, on the following disjoint parts of Alexandersson’s conjecture. [Original statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

| Lower size | Cutoff | Aspect | Pairs |
| --- | --- | --- | ---: |
| $1000\le n\le2071$ | $72\le k\le148$ | $13k\le n\lt14k$ | 8,280 |
| $1000\le n\le2474$ | $67\le k\le165$ | $14k\le n\lt15k$ | 11,314 |

**Formal verification.** Lean 4.33.1 checked the [signed harmonic estimate](../lower-aspect-13/LowerAspect13Harmonic.lean), [Abel bound](../lower-aspect-13/ConjugateHarmonic.lean), the [actual numerator logarithm](../lower-aspect-13/LowerAspect13ActualLog.lean), and the [cutoff-dependent radial bound](CompanionRadial.lean). Their reported axioms are propositional extensionality, classical choice and quotient soundness. Both [original-root theorems](OriginalCompanionBands.lean) passed compilation, axiom audit and replay with Lean’s bundled checker. This verifies the two stated ranges. The all-cutoff theorem has partial Lean coverage. [Verification record](verification.md)

## Argument

Let $H_k(z)=\sum_{j=2}^{k-1}z^j/j$. For $z\ne1$, the real inequality $\log x\le x-1$ at $x=|1-z|^2$ gives

$$
\log|1-z|+\mathrm{Re}(z)\le |z|^2/2.
$$

This bounds the signed inner-circle logarithm before radially transporting it to the contour. At the positive principal pole $s+i\pi$, the other principal contribution is evaluated at $u=(s+i\pi)/(s-i\pi)$. Since $|1-u|=2\pi/\sqrt{s^2+\pi^2}$, summation by parts gives

$$
\mathrm{Re}(H_k(u))\le\min\left(\sum_{j=2}^{k-1}\frac1j,\frac{\sqrt{s^2+\pi^2}}{2\pi}\right).
$$

Indeed $|(1-u)H_k(u)|\le1$ because the decreasing weights start at $1/2$ and the successive differences telescope. This covers the low-height part of the contour at aspect thirteen, where bounding both principal poles by the same absolute harmonic sum loses the necessary margin.

The exact generator certifies the full continuous height intervals, using 1,374 amplitude rectangles through height 143 at aspect thirteen and 1,012 through height 157 at aspect fourteen. Their logarithmic upper bounds are $-1626461/10^6$ and $-1634214/10^6$. The joint squared-error bounds for the minor poles are $938955/10^6$ and $824784/10^6$. These finite inequalities feed the [two-circle interlacing theorem](../mid-aspect-15/MidAspectContour.lean).

## Reproduction

Use the [pinned toolchain and mathlib](../lean/common-pin/README.md). The first command checks the certificate inequalities using rational arithmetic. The second builds and replays the Lean endpoints in a fresh directory.

```sh
python3 -Bu topics/long-cycle-excedances/companion-harmonic/generate_ledger.py
python3 -Bu topics/long-cycle-excedances/companion-harmonic/check.py /tmp/companion-contour-check
```

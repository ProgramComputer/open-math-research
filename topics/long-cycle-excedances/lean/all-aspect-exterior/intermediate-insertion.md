# Comparing original coefficients under insertion

Write $E_{n,k}$ for the strict-excedance enumerator of the permutations of size $n$ whose cycles all have length at least $k$. For $p>0$ put $a_{n,p}=[t^p]E_{n,k}(t)/p^n$. The old and successor rows use the same cutoff. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

The color acceptance count has a nonnegative normalized increment. For $k\ge50$ and $4k\le n$, multiplying this increment by $p$ gives an upper bound of $p/(n+1)+47/(100\sqrt{k})$. The proof uses the beta integral of the binomial mass on the grid and Stirling’s formula at its mode. Keeping the lower bound $5/2$ for the Stirling correction gives the constant $47/100$ throughout the aspect range. Bowen Zuo used monotonicity of the same correction in the supplying proof of a coarser modal estimate. [Grid comparison](OriginalIntermediateGridPeak.lean) · [Sharp modal estimate](../../color-load-bounds/IntermediateBinomialPeak.lean) · [Zuo’s binomial estimate](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/blob/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554/LongCycleBounds/BandBinomial.lean)

For $4p^2\le n$ and $n\ge624$ the original positive-rank coefficient is at most $\min(1,151n/(100kp))$ after normalization, for $2\le k\le n$. The analogous estimate on the residual row gives a second bound on the insertion term. [Original coefficient](../../color-load-bounds/OriginalIntermediateUpper.lean) · [Residual grid](IntermediateResidualGrid.lean)

## Verification

Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, compiled the two coefficient estimates and the acceptance-increment comparison. At commit `940515045d93060bb36b88042e9868f24f01e80c` all 45 source and compiler-input hashes were checked, five bundled module replays exited zero, and the twelve named declarations passed the axiom audit. The log SHA-256 is `276f043b2b9889c23a96661b9d8a8767b23cca03b05844cf579563572ddd9172`. [Hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/46896710095) · [Pinned driver at the checked commit](https://github.com/ProgramComputer/open-math-research/blob/940515045d93060bb36b88042e9868f24f01e80c/topics/long-cycle-excedances/color-load-bounds/check-intermediate-upper.py)

The final comparison transfers the increment from acceptance counts to the original coefficients for $1000\le n\le10000$ and $4p^2\le n$. Its target is

$$
-10^{-6}\le p(a_{n+1,p}-a_{n,p})\le \frac{p}{n+1}+\frac{47}{100\sqrt{k}}+10^{-6}.
$$

The boundary estimate has passed a native Lean build and bundled replay. The composed check of this last transfer is pending. The estimate is an input to the signed-root comparison. [Boundary estimate](../../color-load-bounds/IntermediateTransformError.lean) · [Original-row transfer](OriginalIntermediateStep.lean) · [Composed check](https://github.com/ProgramComputer/open-math-research/actions/runs/46897422527)

Run from the repository root with the pinned compiler on the path and a fresh output directory.

```sh
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-upper.py --plan
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-upper.py /tmp/long-cycle-intermediate-upper
```

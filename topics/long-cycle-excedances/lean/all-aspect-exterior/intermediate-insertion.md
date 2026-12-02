# Comparing original coefficients under insertion

Write $E_{n,k}$ for the strict-excedance enumerator of the permutations of size $n$ whose cycles all have length at least $k$. For $p>0$ put $a_{n,p}=[t^p]E_{n,k}(t)/p^n$. The old and successor rows use the same cutoff. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances)

The color acceptance count has a nonnegative normalized increment. For $k\ge50$ and $4k\le n$, multiplying this increment by $p$ gives an upper bound of $p/(n+1)+47/(100\sqrt{k})$. The proof uses the beta integral of the binomial mass on the grid and Stirling’s formula at its mode. Keeping the lower bound $5/2$ for the Stirling correction gives the constant $47/100$ throughout the aspect range. Bowen Zuo used monotonicity of the same correction in the supplying proof of a coarser modal estimate. [Grid comparison](OriginalIntermediateGridPeak.lean) · [Sharp modal estimate](../../color-load-bounds/IntermediateBinomialPeak.lean) · [Zuo’s binomial estimate](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/blob/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554/LongCycleBounds/BandBinomial.lean)

For $4p^2\le n$ and $n\ge624$ the original positive-rank coefficient is at most $\min(1,151n/(100kp))$ after normalization, for $2\le k\le n$. The analogous estimate on the residual row gives a second bound on the insertion term. [Original coefficient](../../color-load-bounds/OriginalIntermediateUpper.lean) · [Residual grid](IntermediateResidualGrid.lean)

## Verification

Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, compiled the two coefficient estimates and the acceptance-increment comparison. At commit `940515045d93060bb36b88042e9868f24f01e80c` all 45 source and compiler-input hashes were checked, five bundled module replays exited zero, and the twelve named declarations passed the axiom audit. The log SHA-256 is `276f043b2b9889c23a96661b9d8a8767b23cca03b05844cf579563572ddd9172`. [Hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/46896710095) · [Pinned driver at the checked commit](https://github.com/ProgramComputer/open-math-research/blob/940515045d93060bb36b88042e9868f24f01e80c/topics/long-cycle-excedances/color-load-bounds/check-intermediate-upper.py)

The final comparison transfers the increment from acceptance counts to the original coefficients for $1000\le n\le10000$, $k\ge50$, $4k\le n$, $p>0$ and $4p^2\le n$. It gives

$$
-10^{-6}\le p(a_{n+1,p}-a_{n,p})\le \frac{p}{n+1}+\frac{47}{100\sqrt{k}}+10^{-6}.
$$

At commit `68a468b48e2186a9138fa866780329e205a383cd`, the comparison for the original rows passed the pinned build with 47 authenticated sources, seven bundled replays and fourteen named declarations. The independent reviewer traced the two powers $p^n$ and $p^{n+1}$ and both error signs from the color-pair count. The log SHA-256 is `f26db94c5006871cb0352cb02f8d8f4a1b6bec5eba65e4b5b3a862d240fbb9b6`. [Original-row transfer](OriginalIntermediateStep.lean) · [Completed transfer audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46898353834)

**Relative change at distinct ranks.** Suppose $1000\le n<10000$ and $4k\le n\le20k$. For any $p>0$ with $4p^2\le n$ and any $1\le q\le\lfloor7\sqrt n/20\rfloor+1$, the old coefficient $a_{n,q}$ is positive and

$$
-\frac{1}{1000}<\frac{p(a_{n+1,p}-a_{n,p})}{a_{n,q}}<\frac{46}{100}.
$$

The combined build at `1242c63eef0935a9e15caa54169105ce82b7be32` authenticated all 50 repository inputs and the five frozen imports, replayed eight modules and checked fifteen named declarations. The axioms were `propext`, `Classical.choice` and `Quot.sound`. The report in artifact 15614424151 has SHA-256 `c7134473d15b5bf826a09de9ffb4ca12b21531fd02777aab1d5666bfd6a39619`. The agent who independently reviewed the original-row transfer also checked the choice of indices and direction of both inequalities in this last step. That reviewer contributed the previously reviewed central coefficient lower bound and scalar comparison. The relative estimate supplies an input to the signed-root comparison. [Combined theorem](IntermediateRelativeStep.lean) · [Scalar comparison and separate review](https://github.com/ProgramComputer/open-math-research/pull/352) · [Completed combined audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46899237506)

Run from the repository root with the pinned compiler on the path and a fresh output directory.

```sh
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-upper.py --plan
python3 -Bu topics/long-cycle-excedances/color-load-bounds/check-intermediate-upper.py /tmp/long-cycle-intermediate-upper
```

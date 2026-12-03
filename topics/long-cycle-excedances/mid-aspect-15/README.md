# Consecutive long-cycle excedances at intermediate aspects

Let $E_{n,k}(t)$ be the original excedance enumerator on permutations of size $n$ whose cycle lengths are at least $k$. For the same cutoff $k$ in both rows, this package proves that $E_{n,k}/t$ and $E_{n+1,k}/t$ have simple negative zeros and strictly interlace, and that the original rows weakly interlace, on either of these ranges.

| Old size | Aspect | Pairs |
| --- | --- | ---: |
| 1,000 through 3,000 | $15k\le n\lt18k$ | 44,477 |
| 3,001 through 3,995 | $16k\le n\lt18k$ | 24,175 |

The stated counts include every pair in each range. The first range contains 39,143 pairs of old sizes 1,400 through 3,000. The argument addresses the fixed-cutoff consecutive interlacing conjecture under “Permutations with long cycles” in Per Alexandersson’s SymCat. [Original statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) · [Issue #4](https://github.com/ProgramComputer/open-math-research/issues/4)

**Formal verification.** 🟩 Full · Lean 4.33.1. [Original theorems](OriginalMidAspectInterlacing.lean) · [Pinned build and replay](verification.md)

## Proof

At the principal pair of conjugate poles, the real part of the signed harmonic logarithm stabilizes the bound on the actual contour numerator. The radial harmonic loss is at most $19/2$ for cutoffs 56 through 249. At radius at most $(1+3/k)r$, a minor pole in these ranges has positive odd label 3, 5, 7, or 9 after conjugation. The [common contour proof](MidAspectContour.lean) combines joint error bounds from these poles with a real-part trace budget on the same circle. This supplies both the old-row sign and the centered successor sign. The gamma mesh bounds the principal phase at the existing fractional sample. The [aspect-eighteen transfer](../aspect-18/IntermediateAspect18Contour.lean) supplies the ordered exterior roots before that sample.

The generated amplitude rectangles cover the continuous heights through 173 and 199, respectively. They give upper bounds $-1627383/10^6$ and $-1631639/10^6$ on the two logarithmic budgets. The exact minor-pole rectangles give upper bounds $800073/10^6$ and $448719/10^6$ on the corresponding joint squared errors. Each rectangle test uses exact rational arithmetic and Lean rechecks all certificate inequalities.

## Reproduction

Run the following commands with the repository’s pinned Lean toolchain on `PATH`. [Toolchain instructions](../lean/common-pin/README.md)

```sh
python3 -B topics/long-cycle-excedances/mid-aspect-15/generate_ledger.py
python3 -B topics/long-cycle-excedances/mid-aspect-15/check.py /tmp/long-cycle-mid-aspect-check
```

The first command checks and summarizes the exact arithmetic. The second builds the original theorem dependencies, generates and compiles both certificate families, reports the theorem axioms, and runs the bundled Lean kernel replay. Use a fresh project directory for the second command.

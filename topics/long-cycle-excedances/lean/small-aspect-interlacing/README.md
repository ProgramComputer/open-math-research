# Original-row interlacing at aspects two through four

Let $E_{n,k}$ be the strict-excedance enumerator of permutations whose cycles have length at least $k$. For $n\ge10{,}000$, $k\ge2$ and $2k\le n\le4k$, the complete root lists of $E_{n,k}/t$ and $E_{n+1,k}/t$ are simple, negative and strictly interlacing. They have lengths $n-2$ and $n-1$, respectively. The original rows weakly interlace and share a simple zero at zero. Lean 4.33.1 checks the full stated range from the literal permutation enumerators. [Formal theorem](OriginalSmallAspectInterlacing.lean) · [Independent review and audit](verification.md)

The determinant comparison uses the upper-six pole envelope in both slabs. The cutoff residual keeps both angular factors from its multiple-primitive part. The rational budgets prove positivity in the shared middle-angle region. [Cutoff inequalities](SmallAspectCutoffCosts.lean) · [Determinant proof](SmallAspectDeterminant.lean) · [Rational-margin audit](../paired-profile/small-aspect-margin-verification.md)

The determinant also has a strict margin of $33671/10^6$ for $k\ge1667$ and $2k\le n\le4k$ in the same angular band. [Sharper determinant](SharpSmallAspectDeterminant.lean) · [Verification record](sharp-small-aspect-verification.md)

The physical upper-four envelope and revised cutoff subtraction extend the determinant bound to $k\ge1000$ with margin $64071/10^6$. [Cutoff-1000 determinant](UpperFourDeterminant.lean) · [Verification record](upper-four-1000-verification.md)

For the neighboring range $4k\le n\le6k$, Lean checks a determinant margin of $197803/10^6$ at $k\ge1000$ in the same angular band. [Aspect-four-to-six determinant](UpperSix1000Determinant.lean) · [Verification record](upper-six-1000-verification.md)

From the repository root, use pinned Lean 4.33.1 and a fresh destination.

```sh
python3 -Bu topics/long-cycle-excedances/lean/small-aspect-interlacing/check.py /tmp/long-cycle-small-aspect-audit
```

The optional `--import-archive` argument accepts the authenticated common-pin import archive described in the verification record.

# Four interlacing ranges for the original permutation rows

Let $E_{n,k}(t)$ weight each permutation of $n$ labels whose cycles all have length at least $k$ by $t$ raised to its number of strict excedances, and sum the resulting monomials. For every pair in any row of the following table, divide both $E_{n,k}$ and $E_{n+1,k}$ by $t$. The two quotients have complete lists of simple negative roots that strictly interlace, with the successor supplying both outer roots. The original rows weakly interlace at their common simple zero.

| Minimum cutoff $k$ | Lower size $n$ | Distinct pairs below lower size 10,000 |
|---:|---|---:|
| 1667 | $4k\le n\le6k$ | 1,389,444 |
| 1000 | $6k\le n\le10k$ | 1,335,334 |
| 625 | $10k\le n\le16k$ | 705,000 |
| 455 | $16k\le n\le20k$ | 211,905 |

The theorem has no upper limit on $n$. The final column counts all 3,641,683 pairs with $n<10000$. The subranges have no shared endpoints below that size because their first possible shared lower sizes are 10,002, 10,000 and 10,000. [Original theorem](IntermediateOriginalInterlacing.lean) · [Independent scope review](https://github.com/ProgramComputer/open-math-research/pull/362#pullrequestreview-6154500053)

For $n<10000$ the proof uses the old and successor rows at their actual sizes. An upper aspect endpoint can supply the size used for angular estimates because replacing $n$ by a larger number preserves the lower bound on $n\sin^2\theta$. The coefficient and degree in the cutoff contribution retain the actual $n+1-k$ shift. The determinant gives the successor signs for the middle roots. Joining those roots to the ordered exterior roots at the common angular boundary and exhausting the degree gives the complete interlacing. [Determinant](../paired-profile/IntermediateOriginalDeterminant.lean) · [Angular witnesses](IntermediateAngularMiddle.lean) · [Exterior witnesses](../all-aspect-exterior/IntermediateOrderedExterior.lean)

## Formal verification

The focused build at `bb5a0dc61c2f751d0d3e3e7996a5e86b009fb824` used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It compiled 332 repository modules, replayed five modules with the bundled Lean checker and audited ten declarations. The four-range theorem uses `propext`, `Classical.choice` and `Quot.sound`. This is partial coverage of the all-cutoff conjecture. Full publication of that claim requires an end-to-end proof and independent kernel replay. [Verification run](https://github.com/ProgramComputer/open-math-research/actions/runs/46922129201) · [Log artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46922129201/artifacts/15629783788)

Run the command below from the repository root using the pinned toolchain. The SHA-256 of the released log is `5f8a6c0b52065d7a869d2b3661f1d2a7fced638dd1317d281519fd28b2a2a1ed`.

```sh
python3 topics/long-cycle-excedances/lean/paired-profile/check-intermediate-interlacing.py "$(mktemp -d)/audit"
```

# Verification of the large-size original interlacing theorems

The [checked source commit](https://github.com/ProgramComputer/open-math-research/commit/7299272291dec1d17a12a4c1cdd7d8732cf8440b) exports `RepositoryQuotientAudit.original_all_large_sizes` and `RepositoryQuotientAudit.original_all_sizes_large_cutoff`. Its separately specified cycle-period statements are `LargeSizeStatementComparison.from_large_lower_size` and `LargeSizeStatementComparison.from_large_cutoff`. They retain the literal two consecutive original permutation sums and express their complete ordered factorizations, including the common simple zero. [Combined theorem](OriginalAllLargeSizes.lean) · [Literal comparator](LiteralCycleLengthStatement.lean) · [Comparison source](AllLargeOriginalComparison.lean)

The [successful hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46895876001) used Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, and the pinned supplying source at Bowen Zuo’s `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The common import-object archive had SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`. The audited log `all-large-sizes.log` has SHA-256 `5231a0326755fd8271e907b0a95d89397dd5d88b911f848e8e1f5de98186a2cc`. [Retained verification report](https://github.com/ProgramComputer/open-math-research/actions/runs/46895876001/artifacts/15617016655)

From the repository root, run the planner and then the audit with the pinned tools on the path and a fresh output directory. The production command also accepts `--retained-imports /path/to/quotient-import-objects.tar.zst`.

```sh
python3 -B topics/long-cycle-excedances/lean/all-large-sizes/check.py --plan
python3 -Bu topics/long-cycle-excedances/lean/all-large-sizes/check.py /tmp/long-cycle-large-sizes-build
```

## Source and scope review

An agent-assisted reviewer who did not develop the combined lower-size case split or its literal comparator checked both against the original claim. The reviewer contributed the earlier wide-aspect prerequisite. The independent mathematical review here concerns the subsequent case split and statement comparison.

For $n\ge10000$ and $n<2k$ the first-split helper has $k\ge5001$. Its one-cycle branch compares both rows with $n+1<2k$. The complementary boundary case uses $n=2k-1$ and upper size $2k$. The other branches choose the small-aspect proof on $2k\le n\le4k$, the bounded-aspect proof on $4k<n\le48k$, and the wide-aspect proof on $48k<n$. Every branch uses the same cutoff at both sizes. At $(n,k)=(9999,5000)$ the first-split theorem compares sizes $9999$ and $10000$ with old reduced degree $9997$. The pair with lower size $10000$ at the same cutoff starts the small-aspect range.

The reviewer confirmed that the least-period predicate matches the original absence of any shorter positive return at every label. This includes fixed points with period one. Comparing the values of finite labels counts the same strict excedances as the original order. The compared factorizations have $n-2$ and $n-1$ strictly increasing negative roots, respectively. Their nonzero scalars and one factor of $t$ each give exhaustive factorizations and a simple common zero. The successor supplies both outer roots.

The downloaded reports for both checked commits matched the exact ordered dependency traversal of 440 repository sources and 16 explicit frozen imports. The reviewer independently matched all 440 Git source and staged input hashes, recomputed eight Fourier patches and six other compatibility ports, and matched the ten freshly compiled frozen-source hashes. Each run passed seven replays with Lean’s bundled `leanchecker`. The first report has 13 audited declarations and the composed report has 14. All use only `propext`, `Classical.choice` and `Quot.sound`. Independent-kernel replay remains pending.

## Finite criterion

The [composed checked source](https://github.com/ProgramComputer/open-math-research/commit/d737e52e21042e51abdebfc9c549906fd505e30f) adds `LargeSizeStatementComparison.all_cutoffs_iff_finite` and prints the literal row and factorization definitions. The reverse implication first dispatches lower sizes $n\ge10000$, then cutoffs $k\ge5000$, then applies the finite premise. The forward implication restricts the universal statement. The reviewer matched both quantifier domains and the literal comparator in the printed kernel-level statement. The [successful composed audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46905439332) used the same dependency pins. Its [retained log](https://github.com/ProgramComputer/open-math-research/actions/runs/46905439332/artifacts/15625012311) has SHA-256 `3c5c469f0697a72bb707a56bc67518b01ead8ff20acfbe1fa88fdcf22c784abc`.

# Finite two-cycle exterior certificate

For cutoff 65 and old sizes 192 and 193, the original permutation rows have strictly interlacing simple negative quotient roots and weakly interlacing original roots. At each old size the coefficient table is authenticated on its first eight indices from the exact insertion recurrence. The two-cycle phase theorem supplies the middle roots. The exterior certificate finds four ordered old roots before the first middle phase sample and supplies the correct strict successor sign at each root. The check gives both full root lists for these two adjacent pairs.

The exterior arithmetic bounds the signed polynomial on a closed dyadic interval. It applies directed integer Horner to the retained coefficients. The first omitted term and a ratio at most $1/2$ give a bound for the whole omitted tail. Strict opposite signs at the old endpoints give a root, and the successor bound holds throughout the same interval. The certified dyadic cap precedes the seam using $\log 2\ge69/100$.

- [Original pair theorems](FiniteTwoCycleProofK65.lean) in `RepositoryQuotientAudit.FiniteTwoCycleCutoff65.original_pair_192` and `original_pair_193`
- [Checked numerical data](FiniteTwoCycleDataK65.lean), [interval sign theorem](FinitePrefixIntervalSound.lean) and [ordered root transfer](FinitePrefixExterior.lean)
- [Original two-cycle determinant](../two-cycle-determinant/TwoCycleOriginalDeterminant.lean)

## Reproduce

Use Lean 4.33.1 with mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root run the generator and the pinned proof checker in fresh output directories.

```sh
folder=topics/long-cycle-excedances/lean/finite-two-cycle-prefix
python3 -Bu "$folder/generate.py" 65 192 193 --output /tmp/two-cycle-prefix-inputs
python3 -Bu "$folder/check.py" /tmp/two-cycle-prefix-proof
```

The [pinned hosted check](https://github.com/ProgramComputer/open-math-research/actions/runs/46999885390)
at `2f1b540c0c9187d548563416e9d947206dd15076` compiled 61 modules and replayed all
five new modules with the bundled `leanchecker`. Lean 4.33.1 reported
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The four audited declarations use
only `propext`, `Classical.choice`, and `Quot.sound`. The raw verification log
has SHA-256 `a76172c09922bf3104affd15fc445962b0e512f6a300eec588dcd042c78a3c59`.
The regenerated Lean arithmetic input matches the checked data with SHA-256
`9222a954dce4bd1dda46bd738b673ad5a59eca62bb72a8f2c1c16b09ad927c50`.

The integer scout covered 2,159 pairs at old sizes 192 through 250 with
$2k\le n\le3k-2$. A separate calculation using the cycle of the least label
reproduced all 10,369 windows and all 31,107 strict interval checks. Lean
coverage in this package is the two pairs stated above.

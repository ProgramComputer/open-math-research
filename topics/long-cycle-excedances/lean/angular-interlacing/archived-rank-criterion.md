# Original interlacing from a checked archive rank interval

The exact rank test compares an archived list with the ordered keys from the first middle rank through the rank immediately before the analytic entrance. An accepted key yields a record with the literal lower size, cutoff and rank. Its actual reduced-row signs and phase placement supply the corresponding open middle window. The root-list theorem joins these windows to the exterior roots and the analytic windows at and above the entrance. [Rank checker](ArchivedRankSlice.lean) · [Original-row criterion](ArchivedMixedCriterion.lean)

At cutoff 13 and lower sizes 251 through 259, Lean checks that the first middle rank is six. The 239 authenticated archive records cover ranks 6 through 31 for lower sizes 251 through 254, and ranks 6 through 32 for lower sizes 255 through 259. Thus the analytic entrance is 32 or 33 respectively. From that angle through the center, Lean proves both $13\sin\theta\ge5$ and $n\sin^2\theta\ge6/5$. A rational lower bound of $79/200$ for the entrance angle suffices by the cubic sine bound. [Entrance theorem](Cutoff13Entrance.lean) · [Rank fixture generator](generate-cutoff13-ranks.py) · [Original signs and placement](cutoff13-windows-verification.md)

The generic criterion takes the exterior roots, strict placement, original-row window signs and analytic windows as hypotheses. This package supplies the rank and entrance checks. The actual upper-cell sign bound remains the input to the root-list assembly. [Proposed upper-cell bound](https://github.com/ProgramComputer/open-math-research/pull/411)

## Verification

At `e58d8338dde84af8aa1880a271ae91978af6ae2f`, Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` compiled 36 supplying modules. The three criterion modules and the generated `Cutoff13ArchiveRanks` module replayed. `original_interlacing_of_ledger_and_upper_phases`, `cutoff13_entrance_loads` and `cutoff13_archive_ranks` use `propext`, `Classical.choice` and `Quot.sound`. The regenerated rank source has SHA-256 `0be582969be8e9a41a9675462ad20c46286e684d38b1eaea706174c57b22df60`. [Hosted build](https://github.com/ProgramComputer/open-math-research/actions/runs/46972573292) · [Build log](https://github.com/ProgramComputer/open-math-research/actions/runs/46972573292/artifacts/15656171066)

```sh
project=/tmp/omr-archived-rank-criterion
folder=topics/long-cycle-excedances/lean/angular-interlacing
python3 -Bu "$folder/check-archived-criterion.py" "$project"
python3 -Bu "$folder/generate-cutoff13-ranks.py" "$project/Cutoff13ArchiveRanks.lean"
cd "$project"
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Cutoff13ArchiveRanks.olean Cutoff13ArchiveRanks.lean
lake env leanchecker --verbose Cutoff13ArchiveRanks
```

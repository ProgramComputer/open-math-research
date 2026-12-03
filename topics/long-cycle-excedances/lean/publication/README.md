# Stable Lean and independent kernel check

The first-split pilot rebuilds
`OpenMathResearch.LongCycleExcedances.original_through_first_split` and
compares it with the separately written permutation sum and explicit
root factorizations in `LiteralCycleLengthStatement`. The lower size
satisfies $k\le n\lt2k$ with $k\ge8$. The proof includes the first
successor row that can contain two cycles. [Original theorem](../early-first-split/RepositoryThroughFirstSplit.lean) · [Literal statement](../all-large-sizes/LiteralCycleLengthStatement.lean) · [Comparison](AuditLongCycleFirstSplit.lean)

The pilot stages the authenticated common-pin dependency sources and
regenerates the 47 finite certificate modules from the checked data.
The stable build uses Lean 4.36.0 at
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The staging report lists the
hashes before and after each compatibility change. The proof export is
checked independently by the Linux release's Rust Nanoda build at
`4c544ed4099c8227f07d5de77ad1e69fb0740a27`. The existing research build
used Lean 4.33.1 and mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`.
[Prior publication audit and pin](../../../../shared/lean/publication/README.md)

On Linux, run the staging script from the repository root and use a
fresh build and evidence directory.

~~~bash
workspace=$(mktemp -d)
project="$workspace/build"
python3 topics/long-cycle-excedances/lean/publication/prepare_first_split.py "$project"
(
  cd "$project"
  mapfile -t imports < cache-imports.txt
  mapfile -t targets < targets.txt
  lake exe cache get "${imports[@]}"
  lake --wfail build "${targets[@]}"
)
bash shared/lean/publication/replay-kernel.sh "$project" "$workspace/evidence" long-cycle-first-split \
  AuditLongCycleFirstSplit -- \
  OpenMathResearch.LongCycleExcedances.original_through_first_split \
  LiteralCycleLengthStatement.row_eq_enumerator \
  AuditLongCycleFirstSplit.original
~~~

For the assembled theorem, supply the rebuilt Lake workspace and replace
the module and theorem lists with the final declarations. Include the
theorem matching the original claim, the theorem comparing it with the
separate literal statement, and any bridge used in that comparison. The
checker fingerprints the binaries and export, inventories the reachable
declarations and rejects axioms outside the three allowed by the prior
publication audits. Keep the stable build report, staged source hashes,
and both standalone kernel verdicts with the result.

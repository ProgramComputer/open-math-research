# Stable Lean verification of long-cycle excedances

The [all-cutoff verification record](verification.md) covers the literal permutation sums and the separately written statement. The Lean 4.36.0 build and export audit passed. Nanoda checked all 572,831 declarations, with theorem unfolding disabled for four arithmetic proofs. [Source package](sources/) · [Statement review](statement-review.md)

## First-split pilot

The original first-split theorem and its separate literal statement
passed the Lean 4.36.0 source build and replay of the declaration-closed
export with both standalone Lean and Rust Nanoda. Each root uses
`propext`, `Classical.choice` and `Quot.sound`. [Verification receipt](first-split-receipt.json) · [Hosted replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47025869956/job/143978509088)

The first-split pilot rebuilds
`OpenMathResearch.LongCycleExcedances.original_through_first_split` and
compares it with the separately written permutation sum and explicit
root factorizations in `LiteralCycleLengthStatement`. The lower size
satisfies $k\le n\lt2k$ with $k\ge8$. The proof includes the first
successor row that can contain two cycles. [Original theorem](../early-first-split/RepositoryThroughFirstSplit.lean) · [Literal statement](../all-large-sizes/LiteralCycleLengthStatement.lean) · [Comparison](AuditLongCycleFirstSplit.lean)

The pilot stages the authenticated common-pin dependency sources and
regenerates the 47 finite certificate modules from the checked data.
It compares all 51 inputs named by the research receipt before applying
the stable ports.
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
python3 topics/long-cycle-excedances/lean/publication/prepare.py "$project"
(
  cd "$project"
  mapfile -t imports < cache-imports.txt
  mapfile -t targets < targets.txt
  lake exe cache get "${imports[@]}"
  lake build "${targets[@]}"
)
bash shared/lean/publication/replay-kernel.sh "$project" "$workspace/evidence" long-cycle-first-split \
  AuditLongCycleFirstSplit -- \
  OpenMathResearch.LongCycleExcedances.original_through_first_split \
  LiteralCycleLengthStatement.row_eq_enumerator \
  AuditLongCycleFirstSplit.original
~~~

For the assembled theorem, use the production build driver to collect
and authenticate the source files, including the generated certificates
and imported pinned releases. Stage only that source closure in a new
directory. The staging command copies Lean source files and applies the
recorded ports. It reads no research build objects.

~~~bash
python3 topics/long-cycle-excedances/lean/publication/prepare.py "$project" \
  --source-tree "$assembled_sources" --proof-revision "$proof_commit" \
  --module RepositoryOriginalAllCutoffs
~~~

Build the stable workspace as above. Pass it to the replay script with
the final module and theorem lists. Include the
theorem matching the original claim, the theorem comparing it with the
separate literal statement, and any bridge used in that comparison. The
checker fingerprints the binaries and export, inventories the reachable
declarations and rejects axioms outside the three allowed by the prior
publication audits. Keep the stable build report, staged source hashes,
and both standalone kernel verdicts with the result.

## Build space and replay measurements

The first-split staging plan contains 118 proof modules and 19 direct
mathlib imports. Its authenticated dependencies include umbrella
`import Mathlib`, so the cache step loads the full pinned mathlib object
archive. The shared Lean 4.33.1 project held 5.8 GiB of mathlib build
objects and the compiler occupied 2.7 GiB separately. The stable pilot
uses a hosted Linux runner to keep the research cache available and to
use the matching release binaries.

The existing all-large-sizes source plan contains 442 repository
modules and 16 direct frozen-module imports. The all-cutoff assembly
also stages hundreds of authenticated external low-cutoff source
modules and the separately generated finite-range proofs. Run the
staging tool before estimating the full build from the number of local
modules, and use the declaration and expression counts from the proof
export to estimate replay.

The published Catalan audit had 55,664 declarations and a 399,433,127-byte
uncompressed export. The prism audit had 28,385 declarations and a
143,398,964-byte export. These are measured reference sizes from the
archived workflow artifacts. The first-split pilot exported 60,521
declarations and 6,618,151 expressions in 378,160,759 bytes. Its stable
source build took 11 minutes 12 seconds. The export, dependency audit
and two kernel replays took 15 minutes together and peaked at 7,512,816
KiB resident memory. The assembled proof may need a larger hosted
runner. Measure it separately because the finite certificates can have
very different expression counts per declaration.
[Catalan audit artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/45767591098/artifacts/15093426289) · [Prism audit artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/45767591098/artifacts/15091704550)

The first hosted source build found a recursion-depth failure in
`LongCycleFinite.roundedSign_sound` on Lean 4.36.0. The compatibility
patch raises the local limit and preserves the theorem and proof text.
The build records the release's module-system, deprecation and linter
warnings from the older sources. The declaration and independent
kernel audits apply their full checks to the resulting export.
[First hosted build diagnostics](https://github.com/ProgramComputer/open-math-research/actions/runs/47025109023/job/143975975414) · [Local depth port](ports/LongCycleFinite.Rounded.patch)

The staged source and patch hashes from the generalized staging
command match all 118 modules of the successful hosted first-split
build. The durable receipt names that exact hosted checkout.

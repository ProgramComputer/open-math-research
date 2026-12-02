# Original signs at the intermediate dyadic ledger endpoints

This package supplies a sign checker for the original reduced polynomials in
[#4](https://github.com/ProgramComputer/open-math-research/issues/4). For
each checked gap, the two old-row endpoint signs are opposite and both
successor-row endpoints have the prescribed successor sign. The checks use
whole polynomial values of `(LongCycles.enumerator n k).divX` at the archived
negative dyadics.

The generic row theorem checks the Eulerian seed and every intervening
rounded insertion step at the chosen cutoff and prefix width.
[`packedRows_sound`](PackedRowsParameterized.lean)

The recurrence check uses exact natural-number arithmetic on stored packed
words. `RepositoryQuotientAudit.original_ledger_gap_of_check` transfers
the four successful integer tests to the actual polynomials. The endpoint
tests bound the prefix rounding and the omitted tail before asserting a
strict sign. They try the coarse tail bound first and use the sharper test
if needed.

The default check targets the complete cutoff-13 section of the
[witness archive](../../intermediate/witness-ledger/README.md). It contains
239 gaps at lower sizes 251 through 259 and 956 endpoint signs. The
insertion chain starts at row 13 and ends at row 260. The generated
`RepositoryQuotientAudit.LedgerCutoff13.ledgerOriginalSigns` quantifies
over the resulting literal list of archived gaps. Lean 4.33.1 compiled and
replayed the theorem with `propext`, `Classical.choice` and `Quot.sound`.
[Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46952011795) · [Exact receipt](receipt.json)

From the repository root, use a new output directory:

```sh
python3 -Bu topics/long-cycle-excedances/lean/intermediate-sign-reflection/check.py /tmp/omr-ledger-signs
```

The runner uses Lean 4.33.1 and the mathlib revision fixed by the
[common pin](../common-pin/check.py). It builds with warnings treated as
errors, audits the new and generated declarations, and replays those modules with
the bundled checker. The generator verifies both the archive stream
digest and the selected cutoff digest. It writes the generated source
hashes and build plan alongside the Lean files.

The generated modules took 629.707 seconds for 247 row transitions and
232.854 seconds for 956 endpoint signs, including compilation and bundled
kernel replay. These figures reflect 21 row leaves and nine sign leaves.
A larger campaign needs coarser leaves and shared setup before these
per-module times can support a cost estimate.

The rest of the target ledger still needs the same Lean checks and a
geometric readout that joins its signs to the exterior and angular
witnesses.

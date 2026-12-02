# Original signs at the intermediate dyadic ledger endpoints

This package supplies a sign checker for the original reduced polynomials in
[#4](https://github.com/ProgramComputer/open-math-research/issues/4). For
each checked gap, the two old-row endpoint signs are opposite and both
successor-row endpoints have the prescribed successor sign. The checks use
whole polynomial values of `(LongCycles.enumerator n k).divX` at the archived
negative dyadics.

`PackedRowsParameterized.packedRows_sound` checks the Eulerian seed and every
intervening rounded insertion step at the chosen cutoff and prefix width.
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
over the resulting literal list of archived gaps. Its full pinned replay is
pending.

From the repository root, use a new output directory:

```sh
python3 -Bu topics/long-cycle-excedances/lean/intermediate-sign-reflection/check.py /tmp/omr-ledger-signs
```

The runner uses Lean 4.33.1 and the mathlib revision fixed by the
[common pin](../common-pin/check.py). It builds with warnings treated as
errors, checks each printed axiom report, and replays the compiled modules
with the bundled checker. The generator verifies both the archive stream
digest and the selected cutoff digest. It writes the generated source
hashes and build plan alongside the Lean files.

The remainder of the archive still needs successful sign checks and the
geometric readout that joins these signs to the proved exterior and
angular witnesses. This package alone establishes no interlacing endpoint.

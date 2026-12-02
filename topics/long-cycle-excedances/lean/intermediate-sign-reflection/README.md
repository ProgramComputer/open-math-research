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

## Adaptive prefix experiment

Each gap can use one shorter coefficient prefix for all four endpoint checks. The generator identifies a width by exact integer arithmetic. Lean independently checks the selected prefix against the verified rounded recurrence and the full-polynomial tail bound. The row chain stores only as many coefficients as the widest prefix required for its cutoff. The archived lower size, rank and dyadic endpoints are the same in both runs. [Prefix theorem](AdaptiveLedgerPrefix.lean)

Use `--gap-block` to group adjacent lower sizes in the same sign module, keeping every lower size intact. The cutoff-13 benchmark uses a target of 64 gaps per module and 24 row transitions per module. The grouped generator emits 18 proof and data modules for the same 239 gaps and 956 signs as the 32-module fixed-width control. It selects a maximum width of 50 and a mean width of 30, from the control width of 60. [Grouped hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46964949401) · [Control hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46952011795)

The grouped run at `a4b5eab75998be525a8c0638c87ec55c862b7730` compiled and replayed all 18 generated modules with Lean 4.33.1. The original-row theorem uses `propext`, `Classical.choice` and `Quot.sound`. The regenerated source hashes match the hosted pins. Compilation and replay of the row-check modules took 271.357 seconds, and the sign-check modules took 124.828 seconds. The corresponding fixed-width times were 629.707 and 232.854 seconds. The early adaptive runs also replayed the arithmetic modules. Their final readout stopped when `omega` treated a tuple projection as a separate size, which is resolved by exposing the gap size before the tactic. [Hosted log and source pins](https://github.com/ProgramComputer/open-math-research/actions/runs/46964949401/artifacts/15653120959)

The exact numerical plan covers all 540,468 target gaps below lower size 1,000. It selects widths 16, 24, 32, 40 and 50 for 341,191, 141,514, 48,505, 8,871 and 387 gaps, respectively. The mean width is 19.95. Across the recurrence chains, the number of convolution terms falls from 262,151,488 to 52,528,325. Grouping at 64 gaps reduces the projected number of sign modules from 82,261 to 9,228. These are counts of operations and modules in the plan. The hosted experiment measures verification time on the cutoff-13 slice. [Exact planning script](estimate-prefix-cost.py)

```sh
python3 -Bu topics/long-cycle-excedances/lean/intermediate-sign-reflection/check.py /tmp/omr-adaptive-signs --adaptive-prefix --gap-block 64 --block 24
python3 -Bu topics/long-cycle-excedances/lean/intermediate-sign-reflection/estimate-prefix-cost.py
```

## Radix-packed insertion checks

The optional recurrence backend multiplies the Eulerian weight prefix and the decoded lag prefix as integers in a power-of-two radix. Lean checks that each convolution coefficient below the retained width is smaller than the radix. The low digits therefore give the exact convolution. The adapter transfers the packed check to the rounded insertion step used by the existing induction. [No-carry theorem](PackedConvolutionSound.lean) · [Insertion adapter](PackedRecurrenceCheck.lean)

The Lean 4.33.1 replay at `be0dee7f8717b98bdbfb2e9133b3e84fc89d563c` passed all 247 transitions and 956 original-row signs at cutoff 13. All 18 generated source hashes match, and the row checker and terminal theorem use `propext`, `Classical.choice` and `Quot.sound`. The five sign leaves and terminal theorem source are identical to the grouped adaptive control. Row-check compilation and replay took 247.315 seconds, compared with 271.357 seconds in that control. [Packed replay](https://github.com/ProgramComputer/open-math-research/actions/runs/46968553789) · [Log and source pins](https://github.com/ProgramComputer/open-math-research/actions/runs/46968553789/artifacts/15655345529)

```sh
python3 -Bu topics/long-cycle-excedances/lean/intermediate-sign-reflection/check.py /tmp/omr-packed-recurrence --adaptive-prefix --gap-block 64 --block 24 --packed-recurrence
```

# Original signed angular windows at cutoff thirteen

For every one of the 239 archived gaps at cutoff 13 and lower sizes 251 through 259, both positive dyadic magnitudes lie strictly in the corresponding open phase cell. At their negatives the reduced old permutation polynomial has opposite strict signs, and the reduced successor polynomial has strict sign $(-1)^j$ at both endpoints of the gap of rank $j$. The Lean theorem uses the original enumerators at sizes $n$ and $n+1$. [Theorem](OriginalCutoff13Windows.lean) · [Archived witnesses](../../intermediate/witness-ledger/README.md)

The two proofs read the same ordered list of sizes, ranks and dyadic endpoints. The list equality is proved by `rfl` and uses no axioms. The placement theorem checks the gap order, the equality of the two reduced angle fractions with the phase indices $j/n$ and $(j+1)/n$, and the cross-multiplied inequalities from the certified angular fences to the literal endpoints. [Placement readout](AngularLedgerPlacement.lean) · [Original endpoint signs](../intermediate-sign-reflection/README.md)

## Verification

Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib `0df444a360eaa60ab8c11dca51a86af692955474` compiled and replayed `AngularLedgerPlacement`, `Cutoff13Geometry` and `OriginalCutoff13Windows` at `b27a6c0ef974cbe5fbe6ee8d12a168cb0a442541`, together with their supplying proof modules. The generated `Cutoff13Geometry.lean` has SHA-256 `4b5a5b13a2d81f6c9f17f6f5e9b9f0a5792cc047e894167e414049f5f60f11f4`. The axiom report for `RepositoryQuotientAudit.LedgerCutoff13.original_signed_windows` lists `propext`, `Classical.choice` and `Quot.sound`. This is a checked input to the cutoff-13 root-list assembly. [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46956142161) · [Log and generated sign pins](https://github.com/ProgramComputer/open-math-research/actions/runs/46956142161/artifacts/15647004461)

An agent-assisted geometry review independently authenticated the 22 archive shards, compared all 239 ordered gap records in the two generated Lean sources with the archive, and recomputed the original phase boundaries with Arb at 300-bit precision. All 717 strict comparisons passed. The geometry reviewer took no part in developing the placement code and continued the work on the previously reviewed original sign certificate. [Independent geometry checker](review-cutoff13-geometry.py)

Use the pinned Lean version for the first command and `python-flint==0.9.0` for the second. Run from the repository root with a fresh output directory.

```sh
python3 -Bu topics/long-cycle-excedances/lean/angular-interlacing/check-cutoff13-windows.py /tmp/omr-cutoff13-windows
python3 -B topics/long-cycle-excedances/lean/angular-interlacing/review-cutoff13-geometry.py /tmp/omr-cutoff13-windows/generated-ledger-13
```

The log has SHA-256 `16f02a9fc59af308db15eca113ab2a4f686a910ec1a50069f4b4a10f66e4fd6f`.

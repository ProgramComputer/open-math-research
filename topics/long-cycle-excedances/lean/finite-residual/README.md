# Forty original finite interlacing pairs through lower size 34

Lean proves strict interlacing of the simple negative roots of the two original strict-excedance quotients and weak interlacing of the original undivided rows. The rows have sizes $n$ and $n+1$ at the same cutoff $k$. The 40 keys in the [exact roster](pairs.json) have cutoffs eight through eleven and lower size at most 34. The finite cutoff-eight comparison therefore covers every old size 16 through 250 when this theorem is combined with the [existing 219-pair proof](../finite-halfaxis-block/README.md).

The [literal range theorem](FiniteResidualRange.lean) is `RepositoryQuotientAudit.original_short_finite_residual`. It dispatches to the 40 same-cutoff pair statements. Complete coefficient rows are authenticated by the short insertion recurrence. The directed arithmetic checks 449 ordered half-axis windows, 1,796 strict endpoint signs and the 19 odd-center signs. The independent generator uses the cycle containing the least label and evaluates the complete rational polynomials at the same exact dyadics. The ordered window digest is `2d7f00d9fc78d32f0708ee198699d6fd558e7e031c59788a655482a5c29312ec`. The agent-assisted independent scope review matched the JSON keys, the finite dispatch, all 40 leaves, and the disjointness from earlier finite pairs. [Scope review](https://github.com/ProgramComputer/open-math-research/pull/427#pullrequestreview-6162683369)

The [hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/47020551676) used proof commit `5305a9b15857fc0252cd7791038b4626ea7c2738`, Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It reproduced the tracked source bytes, compiled 39 project modules, replayed nine and audited all 41 declared proofs. The quantified theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The raw replay log has SHA-256 `4ebef1ff73d3456e8d296520f3e8497acdc800fd5de6e1d38315c881aaeb16d5`. [Verification report](https://github.com/ProgramComputer/open-math-research/actions/runs/47020551676/artifacts/15678678981)

```sh
topic=topics/long-cycle-excedances/lean/finite-residual
python3 -Bu "$topic/generate.py" /tmp/finite-residual-source
python3 -Bu "$topic/check.py" /tmp/finite-residual-lean
```

The source generator uses Python-FLINT 0.9.0 and reports the independent rational replay before emitting the Lean modules.

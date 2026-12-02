# Original determinant margin in the aspect-two-to-three range

[SmallAspectDeterminant.lean](SmallAspectDeterminant.lean) exports `RepositoryQuotientAudit.original_small_aspect_upper_three_determinant`. For $10000\le3k$, $2\le k$, and $2k\le n\le3k$, the original scaled determinant is strictly greater than $19697/10^6$ when $\sin\theta>0$, $\cos\theta\ge0$, and $n\sin^2\theta\ge6/5$. This includes the portion below $10000$ at cutoffs $k\ge3334$. The theorem provides a middle determinant margin for the interlacing comparison.

The angular estimates for the principal term and the half-scale cutoff atom use $3k$. The slab-zero primitive envelopes also use the upper size $6k$. These estimates transport the original angular inequality by multiplying the size bound by the nonnegative $\sin^2\theta$. The determinant, principal error, bin support, pole weights, and cutoff residual degrees all use the original size $n$. The existing large-size determinant theorem follows from the same argument with its former hypotheses.

The [checked source](https://github.com/ProgramComputer/open-math-research/commit/8319cc6d3bbe6e9131cbf266185736dd73ba4ace) used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The [hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46916936939) compiled 146 repository modules and replayed both modified modules with Lean’s bundled `leanchecker`. All 146 Git source and staged-input hashes matched the report. The two determinant theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The [retained log](https://github.com/ProgramComputer/open-math-research/actions/runs/46916936939/artifacts/15627456257) has SHA-256 `f87a035d3cbb284d72a58be00984753aa567dd82920d1439b994d257959a3153`.

Run from the repository root with the pinned toolchain on the path.

```sh
python3 -B topics/long-cycle-excedances/lean/small-aspect-interlacing/check-upper-three.py --plan
python3 -Bu topics/long-cycle-excedances/lean/small-aspect-interlacing/check-upper-three.py /tmp/long-cycle-upper-three-audit
```

# Virtual-size cutoff atom bound

[RepositoryCutoffJump.lean](RepositoryCutoffJump.lean) proves `OpenMathResearch.LongCycleExcedances.cutoff_jump_head_of_spec_of_virtual_size`. For a permitted slab with ceiling $Xk$, the new bound permits the size assumption $10000\le Xk$. The lower and upper slab inequalities and the angular condition $6/5\le n\sin^2\theta$ still apply to the actual size $n$.

The uniform slab envelopes use $(Xk)\sin^2\theta\ge n\sin^2\theta$. The marked primitive retains truncation $n+1$. The residual coefficients, factorial estimates, sine phase, and cutoff degree use $n$. The existing cutoff atom theorem follows by composing $10000\le n$ with $n\le Xk$.

The [checked source](https://github.com/ProgramComputer/open-math-research/commit/23fe38f51acf788f1aed36b99ed272fe2c6dfda6) was checked with Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The [successful run](https://github.com/ProgramComputer/open-math-research/actions/runs/46911371038) compiled 84 repository modules and replayed seven with Lean’s bundled `leanchecker`. The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. All 84 logged source and staged-input hashes matched the checked commit. The [retained log](https://github.com/ProgramComputer/open-math-research/actions/runs/46911371038/artifacts/15623046416) has SHA-256 `343a57f3b77f33184421e91a84ed68a48a0fb2ac2916f596f0b09f7110e7685c`.

Run from the repository root with the pinned Lean toolchain on the path.

```sh
python3 -B topics/long-cycle-excedances/lean/paired-profile/check-virtual-cutoff.py --plan
python3 -Bu topics/long-cycle-excedances/lean/paired-profile/check-virtual-cutoff.py /tmp/long-cycle-virtual-cutoff-audit
```

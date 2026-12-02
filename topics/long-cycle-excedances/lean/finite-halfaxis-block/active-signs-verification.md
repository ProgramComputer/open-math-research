# Original finite signs from a shorter coefficient block

At cutoff $k=9$, the two pairs with old size $n=36$ and $n=37$ now have exact Lean proofs of strict negative interlacing after removing the common zero, and weak real interlacing before removing it. Each theorem uses the same cutoff in the old and successor rows, with successor size $n+1$. The result covers two pairs. The remaining finite range through old size 250 still needs end-to-end verification.

The arithmetic first checks positivity and coefficientwise log-concavity of each exact row. Both properties hold after weighting coefficient $i$ by a positive modulus to the power $i$. An increasing step before the retained block forces the earlier terms to increase, and a decreasing step after it forces the later terms to decrease. The alternating sum of either omitted list has the sign of its larger end. The checker chooses the block boundaries so these signs both favor the target inequality. A directed dyadic Horner bound on the retained terms then certifies the original sign. Retaining the entire row is permitted.

The numerical leaves import only `Init`. They check 34 ordered half-axis windows, four signs per window, and the central successor sign at $-1$ for old size 37. The recurrence proof authenticates the same coefficient lists against the original permutations. The existing reciprocal root-list theorem supplies the other half, the central root and both full interlacing conclusions.

- [Exact original statements](ActiveCutoffNineProof.lean) in `RepositoryQuotientAudit.ActiveCutoffNine.original_cutoff_nine_36` and `original_cutoff_nine_37`
- [Numerical certificate](ActiveCutoffNineData.lean), [sign soundness](ActiveSignDyadicSound.lean), and [ordered half-axis transfer](ActiveHalfAxis.lean)

## Reproduce

Use Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root run the checker below. It stages the proof closure, checks the input hashes, and replays the new modules using the bundled `leanchecker`.

```sh
python3 -Bu topics/long-cycle-excedances/lean/finite-halfaxis-block/check-active.py \
  /tmp/finite-active-signs
```

The first passing [hosted check](https://github.com/ProgramComputer/open-math-research/actions/runs/46995006890)
used `b582602e2792154bd14f91505d28209ce487c835`, compiled 32 repository
modules, replayed all nine new modules, and audited 16 declarations. Both
original conclusions use only `propext`, `Classical.choice`, and `Quot.sound`.
The raw log SHA-256 is
`ddd0d3df96821534303a360ae386ffa06e608542551b92e167e98793c83c5839`.
The reused common import archive SHA-256 is
`000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`.
The PR runs the same checker on the final source after removing an unused bound.

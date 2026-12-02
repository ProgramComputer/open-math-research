# Nonprincipal and regular costs below the direct size threshold

Let $X$ be the upper endpoint of the slab and let $n$ be the old
permutation size. The two original-row cost bounds now need
$10000\le Xk$ and $n\le Xk$, together with the existing lower aspect,
angle, and rounded recurrence hypotheses. They bound the same
finite nonprincipal value cost and finite regular numerator cost by
the existing slab estimates. The old theorem names retain their
hypotheses and follow from these bounds.

The inequality $n\sin^2\theta\le Xk\sin^2\theta$ permits applying the
linear primitive envelope at the upper endpoint $Xk$. That envelope
accepts a separate degree truncation, which is instantiated at the
actual $n+1$. The two finite sums, their support restrictions, and
their pole weight bounds use the actual row $n$.
[Angle transport](IntermediateRegularInputs.lean) · [Nonprincipal theorem](RepositoryNonprincipalCost.lean) · [Regular theorem](RepositoryRegularCost.lean)

The exported original-row inequalities are
`OpenMathResearch.LongCycleExcedances.original_nonprincipal_value_head_of_slab_size`
and
`OpenMathResearch.LongCycleExcedances.original_regular_numerator_head_of_slab_size`.
These are two components of the determinant estimate. The principal
and isolated cutoff terms are separate proof obligations.

## Verification

Lean 4.33.1 compiled the four changed modules natively on arm64 macOS
with the pinned dependencies and `-DwarningAsError=true`. The hosted
Linux audit compiled 76 repository modules, replayed all four changed
modules with the bundled checker, and audited 12 declarations. Both new
original-row inequalities use only `propext`, `Classical.choice`, and
`Quot.sound`. All 76 source and staged compiler-input hashes matched the
local driver plan. The verified repository commit is
`e70d8a92fd065a69f82b1c1bab0270e108ef9776`.
[Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46911347301)

The compiler commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and
Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. The supplying
cutoff-six source by Bowen Zuo is frozen at
[`46dc6e9`](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554).
The hosted log has SHA-256
`9e6b390290de92aa5ccb331eed48980844c9de348763c4d3fddfa9f04401d2b1`.
[Log artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46911347301/artifacts/15624420714)

| Module | Audited source SHA-256 |
| --- | --- |
| `IntermediateRegularInputs` | `e9a2b73fd979871d940931a7a9b6d5feeadc59f01c03c6001bbf5293f42caf87` |
| `RegularValueCost` | `2831cb4e669d33919415316c7f01ac26a4cdf57e00b14bf79730a917448f7000` |
| `RepositoryNonprincipalCost` | `1818787155f7a2ce8f18ac1c1afa4bf501d1fadf54d2a782578cb772e57767df` |
| `RepositoryRegularCost` | `d51ba5ea57c3b50769759bec75cd1b10240b34fedd603ec3295334dba68619ef` |

Run from the repository root with Lean 4.33.1 and Lake on the path.
The driver also accepts `--retained-imports` for the authenticated
supplying object archive.

~~~sh
python3 -Bu topics/long-cycle-excedances/lean/paired-profile/check-intermediate-regular.py /tmp/intermediate-regular
~~~

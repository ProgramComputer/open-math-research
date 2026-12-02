# Original consecutive interlacing at cutoffs at least 3334

For every cutoff $k\ge3334$ and every old size $n\ge k$, the original
adjacent permutation excedance rows have strictly interlacing negative
roots after their common simple zero is removed. The original pair
weakly interlaces. The two rows have sizes $n$ and $n+1$ at the same
cutoff. The old reduced degree is $n-2$.
[Joint theorem](OriginalAllSizesHighCutoff.lean)

For $n\ge10000$ the checked all-large-size theorem applies. For
$n<2k$ the first-split theorem includes the pair with successor size
$2k$. In the remaining case, $2k\le n<10000$, the cutoff ensures
$10000\le3k$, $n\le3k$, and $6000\le n$. The low-aspect exterior
list lies below the intermediate seam, and the positive upper-three
determinant supplies the signed middle roots above it. The seam theorem
joins these lists at the actual row size and invokes the original
quotient readout.
[Large-size theorem](../all-large-sizes/OriginalAllLargeSizes.lean) · [First-split theorem](../early-first-split/README.md) · [Seam assembly](IntermediateLiteralInterlacing.lean)

For cutoffs at least eight, the universal strict reduced statement
and the universal literal cycle-period factorization statement each
have an equivalent finite criterion with

$$
8\le k<3334,\qquad 2k\le n<10000.
$$

The first-split theorem handles $n<2k$ also for the finite cutoff
interval, with 47 checked certificate cases for $8\le k\le54$.
The displayed region contains $\sum_{k=8}^{3333}(10000-2k)=22{,}147{,}834$
pairs before applying other verified subregions. The finite criterion
expresses the remaining verification obligation for these two uniform
statements.
[Strict reduced and literal criteria](ReducedFiniteCriterion.lean)

## Verification

[Lean 4.33.1 run 46921462833](https://github.com/ProgramComputer/open-math-research/actions/runs/46921462833) passed at commit [`09f4c34`](https://github.com/ProgramComputer/open-math-research/commit/09f4c34c46b964d9d33ff2eff71733879851ca66). The Lean commit was `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, the mathlib revision was `0df444a360eaa60ab8c11dca51a86af692955474`, and the supplying project revision was `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The run regenerated the 47 first-split cases and their join, compiled 473 repository modules, and replayed the 48 generated modules and the three new modules with Lean’s bundled checker. I matched every recorded repository source and staged-input hash against the pinned source and reproduced all 48 first-split inputs. The five new theorem axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`. The generic seam theorem also compiled and replayed on native Lean 4.33.1. [Hosted log](https://github.com/ProgramComputer/open-math-research/actions/runs/46921462833/artifacts/15635905127)

The raw log SHA-256 is `2c75a7242e4d7e43f2da2f11e33f9ebf3debf38f63657408f9889e4d94aae289`. For reproduction, start from the source pin with the pinned Lean on the path and a fresh output directory.

```sh
python3 -B topics/long-cycle-excedances/lean/all-sizes-high-cutoff/check.py --plan
python3 -Bu topics/long-cycle-excedances/lean/all-sizes-high-cutoff/check.py /tmp/all-sizes-high-cutoff
```

The merge into research includes the later checked [cutoff-1667 determinant prerequisites](https://github.com/ProgramComputer/open-math-research/pull/366). Four earlier compiled modules changed there (`AtomMultipleCost`, `AtomWindowAggregate`, `RepositoryMultipleAtom`, and `RepositoryNonprincipalCost`). The updated sources retain their old entry points. The end-to-end receipt above covers the precise older source pin. The broader all-size recomposition includes these updated prerequisites and the two cutoff-3334 terminal modules. [Composed regression](https://github.com/ProgramComputer/open-math-research/pull/373)

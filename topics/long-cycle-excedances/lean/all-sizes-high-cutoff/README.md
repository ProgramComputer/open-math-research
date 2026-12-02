# Consecutive interlacing at every cutoff of at least 1000

For every $k\ge1000$ and every $n\ge k$, the strict-excedance polynomials of permutations with minimum cycle length $k$, at sizes $n$ and $n+1$, strictly interlace after division by their common simple zero. Their remaining zeros are simple and negative. The original pair weakly interlaces. [Lean theorem for the original enumerators](ThousandAllSizes.lean)

The cases $n\ge10000$ and $n\lt 2k$ use the large-size and first-split theorems. For $2k\le n\lt 10000$ the cutoff bound gives $n\lt 10k$. The two positive determinant bounds join the signed exterior roots for $2k\le n\le4k$ and $4k\lt n\lt 6k$. The checked intermediate-band theorem includes the boundary $n=6k$ and supplies the rest. [Assembly](ThousandAllSizes.lean) · [Lower determinant](../small-aspect-interlacing/UpperFourDeterminant.lean) · [Middle determinant](../small-aspect-interlacing/UpperSix1000Determinant.lean)

For the literal cycle-length claim at all $k\ge8$, the finite criterion retains $8\le k\lt 1000$ and $2k\le n\lt 10000$, outside the four intermediate bands listed below. The box contains 8,921,056 pairs. The bands remove 916,905 of them. The resulting equivalence has **8,004,151 pairs**. [Literal finite criterion](ThousandFiniteCriterion.lean) · [Independent enumeration and source review](https://github.com/ProgramComputer/open-math-research/pull/384#pullrequestreview-6157265806)

### Cutoff-1000 verification

At commit `a8fc611958c673e06e671400288999e7c196603e` the focused Linux build used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and supplying development `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. Independent reconstruction matched 488 source and staged input hash pairs and all 48 generated first-split inputs. The bundled Lean checker replayed 61 modules. The 21 audited endpoint declarations used only standard Lean axioms. The raw log in artifact `15643609936` has SHA-256 `d997c853fa280c71aea231b335a65976b317e03e80b4fd54716809258bc6fdcf`. The independent source review checked the old and new sizes, rank and signs, cutoff boundaries, and finite equivalence. [Build and axiom audit](https://github.com/ProgramComputer/open-math-research/actions/runs/46940348160) · [Archived report](https://github.com/ProgramComputer/open-math-research/actions/runs/46940348160/artifacts/15643609936)

The [second complete build](https://github.com/ProgramComputer/open-math-research/actions/runs/46952087777) at `c72a059f6f27e2df4304464e51793cf4c6b88b63` incorporated the four revised small-residue modules. Independent reconstruction again matched 488 staged inputs, 48 regenerated modules, 61 bundled replays and 21 endpoint axiom reports. The raw [report](https://github.com/ProgramComputer/open-math-research/actions/runs/46952087777/artifacts/15654575115) has SHA-256 `97e415e7f7b68564c2656d4db4044bad619253ecd8b7b4edc0f70179c0476871`. One further supplier, `SmallCutoffCircle`, changed before integration. Both of its previously imported theorem statements are identical. Its new proof and the additional aspect-dependent theorem passed the separate [strict boundary replay](https://github.com/ProgramComputer/open-math-research/actions/runs/46953848591) and [intermediate-row replay](https://github.com/ProgramComputer/open-math-research/actions/runs/46953969901). The second 488-module receipt applies to its specified commit.

From the repository root, run the following with a fresh output directory.

```sh
python3 -Bu topics/long-cycle-excedances/lean/all-sizes-high-cutoff/check.py /tmp/long-cycle-1000 --thousand
```

## Earlier cutoff-1667 theorem

For each $k\ge1667$ and every $n\ge k$, take the excedance enumerators of permutations of sizes $n$ and $n+1$ whose cycles all have length at least $k$. After dividing each row by $x$, the two rows have simple negative roots in strict interlacing order. The smaller reduced row has degree $n-2$. The original rows weakly interlace and share their simple zero. [Lean theorem](SharpAllSizes.lean)

The proof separates $n\ge10000$ and $n<2k$ using the large-size and first-split theorems. In the remaining region, $2k\le n<10000$, the exterior root list and a positive determinant give the original interlacing up to $n=4k$. Above that point $n<6k$, so the checked intermediate-range theorem applies. [Assembly](SharpAllSizes.lean) · [Determinant bound](../small-aspect-interlacing/SharpSmallAspectDeterminant.lean)

For the original cycle-length statement at all cutoffs $k\ge8$, Lean proves an equivalence with the remaining pairs $8\le k<1667$, $2k\le n<10000$, outside the following four bands. Both ends of each size interval are included.

| Minimum cutoff | Old sizes |
| --- | --- |
| $1667$ | $4k\le n\le6k$ |
| $1000$ | $6k\le n\le10k$ |
| $625$ | $10k\le n\le16k$ |
| $455$ | $16k\le n\le20k$ |

The criterion contains **11,560,595** pairs. This count measures the outstanding obligation in this particular equivalence. [Literal finite criterion](SharpFiniteCriterion.lean)

### Cutoff-1667 verification

Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) checked the theorem at source commit `b1dfe1805bfd8e437fe0fdf93f1d1a234207950d` with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and supplying project `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. Reconstructing the inputs reproduced all 479 source and staged hash pairs and all 48 generated first-split modules. Lean’s bundled checker replayed 57 modules. The 15 endpoint declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The independent agent-assisted source review compared the two original enumerators, the finite criterion, and the range assembly. The reviewer's earlier work on determinant prerequisites is disclosed in the report. [Build](https://github.com/ProgramComputer/open-math-research/actions/runs/46932651206) · [Raw log](https://github.com/ProgramComputer/open-math-research/actions/runs/46932651206/artifacts/15638353193) · [Source review](https://github.com/ProgramComputer/open-math-research/pull/373#pullrequestreview-6156081104)

The log SHA-256 is `082450f64e8bce99a79373088a6d4bd736ab0ca378980c89111023a928384dbb`. From the repository root, use a fresh output directory.

```sh
python3 -Bu topics/long-cycle-excedances/lean/all-sizes-high-cutoff/check.py /tmp/long-cycle-1667 --sharp
```

## Earlier cutoff-3334 theorem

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

### Cutoff-3334 verification

[Lean 4.33.1 run 46921462833](https://github.com/ProgramComputer/open-math-research/actions/runs/46921462833) passed at commit [`09f4c34`](https://github.com/ProgramComputer/open-math-research/commit/09f4c34c46b964d9d33ff2eff71733879851ca66). The Lean commit was `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, the mathlib revision was `0df444a360eaa60ab8c11dca51a86af692955474`, and the supplying project revision was `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The run regenerated the 47 first-split cases and their join, compiled 473 repository modules, and replayed the 48 generated modules and the three new modules with Lean’s bundled checker. I matched every recorded repository source and staged-input hash against the pinned source and reproduced all 48 first-split inputs. The five new theorem axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`. The generic seam theorem also compiled and replayed on native Lean 4.33.1. [Hosted log](https://github.com/ProgramComputer/open-math-research/actions/runs/46921462833/artifacts/15635905127)

The raw log SHA-256 is `2c75a7242e4d7e43f2da2f11e33f9ebf3debf38f63657408f9889e4d94aae289`. For reproduction, start from the source pin with the pinned Lean on the path and a fresh output directory.

```sh
python3 -B topics/long-cycle-excedances/lean/all-sizes-high-cutoff/check.py --plan
python3 -Bu topics/long-cycle-excedances/lean/all-sizes-high-cutoff/check.py /tmp/all-sizes-high-cutoff
```

The merge into research includes the later checked [cutoff-1667 determinant prerequisites](https://github.com/ProgramComputer/open-math-research/pull/366). Four earlier compiled modules changed there (`AtomMultipleCost`, `AtomWindowAggregate`, `RepositoryMultipleAtom`, and `RepositoryNonprincipalCost`). The updated sources retain their old entry points. The end-to-end receipt above covers the precise older source pin. The broader all-size recomposition includes these updated prerequisites and the two cutoff-3334 terminal modules. [Composed regression](https://github.com/ProgramComputer/open-math-research/pull/373)

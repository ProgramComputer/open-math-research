# Exhaustive case split for the original adjacent rows

**Formal verification**　🟨 Partial · Lean 4. The range proof is complete. The assembly with the original root lists is pending.

[Alexandersson’s conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) compares the unweighted permutation rows at lower size $n$ and successor size $n+1$ with the same minimum cycle length $k$. The [all-cutoff argument](../README.md) gives the separate credits for $3\le k\le7$.

## What Lean checks

For any predicate $P(n,k)$, the 18 implications in [complete_aspect_cover](CompleteAspectCover.lean) suffice for $P(n,k)$ at every $8\le k\le n$. The first reduction uses $k\ge223$ or $n\ge3996$. In the remaining rectangle the proof splits at $n=2k$, $n=250$, $n=1000$ and the two-cycle and contour bounds. The adaptive ranges include both endpoints. If an adaptive range fails, its cutoff threshold supplies an upper bound on $k$ in that band.

[PhysicalResidualIntervals](PhysicalResidualIntervals.lean) proves that the remaining cases with $251\le n\lt1000$ and $4k\lt n\lt13k$ lie in 80 explicit intervals, one per cutoff from 20 through 99. The [generator](generate_complete.py) writes each interval numerically. Lean checks all endpoints against the proved bounds by splitting on $k$. The intervals contain 25,447 pairs, including nine pairs at $n=4k$ already in the earlier range. [AdaptiveThresholdAgreement](AdaptiveThresholdAgreement.lean) identifies the Boolean selector with the generated occupation predicate by reflexivity.

[OriginalCompleteAtLeastEight](OriginalCompleteAtLeastEight.lean) specifies the final application to strict interlacing after division by $X$ and weak interlacing of the original rows. It requires all original range modules, including the generated physical root lists and the finite proof for $2k\le n\le250$. The final target uses the [literal permutation sums and complete factorizations](../../lean/all-large-sizes/LiteralCycleLengthStatement.lean).

## Verification record

On December 2, 2026 (Chicago), Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` compiled the following modules. The bundled `leanchecker --verbose` replayed each module successfully. Independent kernel replay of the original all-cutoff theorem remains pending.

| Module | Axioms reported for public lemmas |
|---|---|
| CompleteAspectCover | `propext`, `Quot.sound`, and `Classical.choice` for the full split |
| PhysicalResidualIntervals | `propext`, `Quot.sound` |
| PhysicalCutoffCover | `propext`, `Quot.sound` |
| AdaptiveThresholdAgreement | None |

From the repository root, use a fresh output directory with the [common pinned project](../../lean/common-pin/README.md). The [workflow](../../../../.github/workflows/long-cycle-complete-cover.yml) supplies the pin and mathlib cache for the first three modules.

```sh
src="$PWD/topics/long-cycle-excedances/all-cutoffs/lean"
cd "$project"
lake env python3 -Bu "$src/check_cover.py" "$project/cover"
```

The driver generates the interval proof, compiles each module with `lean -DwarningAsError=true -o Module.olean Module.lean`, audits the named declarations and replays the module. Add `--adaptive` in a project containing the compiled `OccupationAdaptiveRanges` to check the fourth module. Use `--original` only in a project containing all the original theorem dependencies. Each run requires a fresh output path.

## Combining the original proofs

The [alignment driver](align_occupation.py) replaces the earlier occupation bound with the version needed for short rows, including the lower endpoint and cutoff nine. It removes the compiled objects of every changed module and its dependents before recompilation. The [physical proof driver](realign_physical.py) regenerates the signed windows from the original ledger and checks the sources byte for byte. It rebuilds the dependent slab, location and root-list proofs in [four disjoint groups](physical_groups.py), checks the two axiom reports at every cutoff and replays each root module.

The [assembly driver](assemble.py) requires all four groups and the five remaining proof archives. It checks their hashes and reachable imports, rejects different sources for a shared module, and compares the literal permutation definition with the tracked statement. The [final declaration](OriginalLongCycleExcedance.lean) applies the attributed small-cutoff proof to the literal theorem from eight onward. Run the checker with `--all-cutoffs` to include the final axiom audit and bundled replay. The driver also creates a source-only archive of reachable modules. These are the checks required for the research theorem. Independent replay on the publication toolchain is a separate check.

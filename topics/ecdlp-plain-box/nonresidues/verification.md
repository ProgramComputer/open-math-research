# Verification of the short-interval condition

The sources define admissibility by the affine equation and nonsingularity by the nonvanishing short Weierstrass discriminant. The endpoints are `ShortInterval.necessary_all`, `ShortInterval.density` and `ShortInterval.best_threshold`. They cover the two interval statements and the lower bound on the maximum unsigned factor. The asymptotic implication for the coverage conjecture is given in the topic README.

The development toolchain is Lean 4.33.1. The publication toolchain is pinned in [the shared manifest](../../../shared/lean/publication/lake-manifest.json) to Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root, use a clean output directory.

```sh
bash topics/ecdlp-plain-box/nonresidues/lean/prepare.sh
(cd .short-interval && lake exe cache get Mathlib.NumberTheory.LegendreSymbol.Basic Mathlib.Tactic && lake build ShortInterval)
```

The [arithmetic review](arithmetic-review.md) independently reconstructs the cubic, its root separation and the threshold. The Lean file contains a separate proof of the counting bound.

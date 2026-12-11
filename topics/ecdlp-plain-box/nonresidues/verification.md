# Verification of the short-interval condition

The sources define admissibility by the affine equation and nonsingularity by the nonvanishing short Weierstrass discriminant. The endpoints are `ShortInterval.necessary_all`, `ShortInterval.density` and `ShortInterval.best_threshold`. They cover the two interval statements and the lower bound on the maximum unsigned factor. The asymptotic implication for the coverage conjecture is given in the topic README.

The development toolchain is Lean 4.33.1. The publication toolchain is pinned in [the shared manifest](../../../shared/lean/publication/lake-manifest.json) to Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root, use a clean output directory.

```sh
bash topics/ecdlp-plain-box/nonresidues/lean/prepare.sh
(cd .short-interval && lake exe cache get Mathlib.NumberTheory.LegendreSymbol.Basic Mathlib.Tactic && lake build ShortInterval)
```

The [arithmetic review](arithmetic-review.md) independently reconstructs the cubic, its root separation and the threshold. The Lean file contains a separate proof of the counting bound.

## Checked research build

At [commit 7838d634](https://github.com/ProgramComputer/open-math-research/commit/7838d63410abe3f16bd919cb09ca43def3468ee9), Lean 4.36.0 and Rust Nanoda at `4c544ed4099c8227f07d5de77ad1e69fb0740a27` accepted the same export of 15,664 declarations. Its SHA-256 was `0100ac561764254bed0a6120547138606e2e556e04710ff869b3c71b8ee89684`. The audit of the nonemptiness and counting statements found only `propext`, `Classical.choice` and `Quot.sound`. The sharp placement bound used only `propext` and `Quot.sound`. [Hosted research replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48785732755)

## Independent specification

A blind reviewer wrote [three propositions](lean/ShortReference.lean) directly from the affine equation, full discriminant, integer root placement and finite sets. The [original review](blind-review.md) identified an omitted formal endpoint for attainment. The [companion proof](lean/ShortSolution.lean) includes that endpoint and connects the independent definitions to the named statements. The workflow compares all three theorem types in the closed export. Rebuild with `lake build ShortSolution` in the prepared directory.

The [stable replay of the companion proof](https://github.com/ProgramComputer/open-math-research/actions/runs/48789172978) at [commit 27ed065b](https://github.com/ProgramComputer/open-math-research/commit/27ed065b2e5a1466938d850877a933c4f93c5c44) accepted 15,709 declarations in both kernels. The export SHA-256 was `43b9f241f65ca6203c0f77df14be64c98564f12b0ef381bd2b45ed6bdd195204`. All three reference theorems used only `propext`, `Classical.choice` and `Quot.sound`. Their exported types matched the reviewer's nonemptiness, counting and attained-minimum specifications. The attained minimum is restricted to the integer root placements defined there. The original fixed-order coverage conjecture remains open.

To reproduce the comparison, run the following from the repository root after building `ShortSolution` with the pinned toolchain.

```sh
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .short-interval "$out" short ShortSolution -- \
  ShortInterval.referenceNonempty ShortInterval.referenceDensity ShortInterval.referenceSharp \
  ShortInterval.necessary_all ShortInterval.density ShortInterval.best_threshold
python3 -I topics/ecdlp-plain-box/nonresidues/lean/compare.py "$out/short/solution.ndjson"
```

## Publication replay

The [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/48790500902) at [commit 2073ce29](https://github.com/ProgramComputer/open-math-research/commit/2073ce29ebf34aaec4d495938f55a7298c94e38f) reproduced the six-root export byte for byte on the pinned stable release. The official kernel and Nanoda accepted 15,709 declarations, and all three theorem types matched the independently specified propositions. The reviewed source changes in this package resolve the attainment objection. The paper and formal endpoints establish a partial result for the prescribed-model coverage question.

## Proof source archive

[Version DOI 10.5281/zenodo.25091910](https://doi.org/10.5281/zenodo.25091910) · [Verified main commit 7e5f499c](https://github.com/ProgramComputer/open-math-research/commit/7e5f499c6c77208caee9bb372f9bde56583d1ac3) · [Replay on that commit](https://github.com/ProgramComputer/open-math-research/actions/runs/48790869413)

The archive contains the three checked Lean files defining the model, the independent specification and the proof. An unauthenticated public download gave ZIP SHA-256 `831ad450258f4e8cad4417676fe2a293224e7a1825463f4f488abe0ba0d1cfcf`. Each file matched the verified commit byte for byte. The build instructions, manuscript and review records are in this repository.

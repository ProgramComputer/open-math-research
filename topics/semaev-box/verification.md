# Verification of the box-shift determinant threshold

The [specification](lean/BoxStatement.lean) imports definitions only. The [integer Sylvester expansion](lean/BoxResultant.lean) and [polynomial and shift definitions](lean/BoxDefinitions.lean) fix the original objects. The [two endpoints](lean/BoxSolution.lean) are BoxShift.original and BoxShift.secp256k1. The former includes both the supremum and the exact strict determinant criterion. The latter rules out passing that criterion for the specified curve parameters when $H^m\ge p$.

The initial development build used Lean 4.33.1. Both endpoints compiled with only propext, Classical.choice and Quot.sound. The following publication checks use the release sources after the port described below.

## Reproduction

Use the [shared manifest](../../shared/lean/publication/lake-manifest.json), Lean 4.36.0 at 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The [workflow](../../.github/workflows/semaev-box.yml) runs on Ubuntu 24.04. Start in the repository root with no .box directory.

```bash
bash topics/semaev-box/lean/prepare.sh
(cd .box && lake exe cache get && lake build BoxSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .box "$out" box BoxSolution -- \
  BoxShift.original BoxShift.secp256k1 BoxShift.threshold \
  BoxShift.upper BoxShift.sharp BoxShift.independent_shift_upper \
  BoxShift.det_gridMatrix BoxShift.det_gridMatrix_attain BoxShift.natAbs_det_scaledShiftMatrix_ge \
  BoxShift.Semaev.topBox BoxShift.Semaev.coeff_polynomial BoxShift.Semaev.fold_top
python3 -I topics/semaev-box/lean/compare.py "$out/box/solution.ndjson"
```

## Porting history

The [first stable run](https://github.com/ProgramComputer/open-math-research/actions/runs/48598558508) stopped in the definitions because mathlib changed its multivariate coefficient API. The port uses polynomial-first projections and the corresponding zero-coefficient simplification. This was a library compatibility issue. The shift budgets, matrix entries and inequalities did not change.

## Checked release

The [verification run](https://github.com/ProgramComputer/open-math-research/actions/runs/48599094282) at [commit 3b6f7057](https://github.com/ProgramComputer/open-math-research/commit/3b6f7057f42900e2806a28f683f014f8b9d393b6) passed. Lean 4.36.0 was the latest stable release. The official Lean kernel and the independent Rust Nanoda kernel at `4c544ed4099c8227f07d5de77ad1e69fb0740a27` accepted the same 17,736 declarations. The closed export had SHA-256 `f2095b9f9c0a098d79da715692fc81099e2b70ea05b4001ae36ba7f2b62e45f3`.

The dependency audit covered all twelve roots in the command above. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The [comparison script](lean/compare.py) checked both type references and the presence of their definitions in the export. It found `BoxShift.original : BoxShift.claim` and `BoxShift.secp256k1 : BoxShift.secpClaim`. The workflow artifact contains the toolchain identifiers, axiom summary, statement report and both kernel logs.

## Independent checks

The [blind agent-assisted review](review.md) compared the statement and proof with the two source reports and the SEC 2 parameters. The [independent checker](check.py) tests the counting inequality on 131,322 positive-weight subsets and separately expands the four-variable Sylvester determinant. Run `python3 topics/semaev-box/check.py` with assertions enabled. The Lean proof uses no output of this computation.

The verified theorem is about the integer matrix for the recursively defined polynomial. The interpretation as reduction of integral lifts is explained in the [argument](proof.md). There is no assertion that a small determinant solves a discrete logarithm.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.25063349](https://doi.org/10.5281/zenodo.25063349) · [Verified main commit 790eeeed](https://github.com/ProgramComputer/open-math-research/commit/790eeeed9e5b3154c7311eae8bf2ce5d8e56f41b) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48599891270)

The publication build checked 17,736 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `f2095b9f9c0a098d79da715692fc81099e2b70ea05b4001ae36ba7f2b62e45f3`. The archive contains just the 14 checked Lean sources from this build. To restore the project, run the preparation command above at the verified commit and extract the archive into `.box/` with paths preserved. The downloaded public ZIP had SHA-256 `7aa2bf15dfe381d494b2977039e2dd91a4fa96dd8163b3e02d4b9b40459458f9`. All 14 files matched the verified commit byte for byte.

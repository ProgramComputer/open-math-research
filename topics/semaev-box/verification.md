# Verification of the box-shift determinant threshold

The [specification](lean/BoxStatement.lean) imports definitions only. The [integer Sylvester expansion](lean/BoxResultant.lean) and [polynomial and shift definitions](lean/BoxDefinitions.lean) fix the original objects. The [two endpoints](lean/BoxSolution.lean) are BoxShift.original and BoxShift.secp256k1. The former includes both the supremum and the exact strict determinant criterion. The latter rules out passing that criterion for the specified curve parameters when $H^m\ge p$.

The local development build used Lean 4.33.1. Both endpoints compiled with only propext, Classical.choice and Quot.sound. The stable build and independent replay are pending.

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

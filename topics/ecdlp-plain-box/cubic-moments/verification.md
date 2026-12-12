# Verification of the cubic interval moments

The six publication endpoints cover the exact prefix and critical moments, the norm classification, the two orderings of the exceptional collision, the parameter-orbit tail estimate and its $144/(5X)$ lower-tail consequence. The [independent specification](lean/Independent.lean) and its [lower-tail supplement](lean/ConstantReference.lean) define the point count by the affine equation and the arithmetic correction by a finite set of integer norm solutions. [Five proof bridges](lean/CubicSolution.lean) · [Lower-tail proof bridge](lean/CubicLowerSolution.lean) · [Exact claim](claim.txt)

## Reproduction

The publication build uses Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The replay script checks those pins before invoking the official checker and the independently implemented Rust Nanoda kernel at revision `4c544ed4099c8227f07d5de77ad1e69fb0740a27`. From a fresh checkout, run the following commands in Bash 4 or later.

```sh
bash topics/ecdlp-plain-box/cubic-moments/lean/prepare.sh
(
  cd .cubic-moments
  mapfile -t imports < <(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
  lake exe cache get "${imports[@]}"
  lake build CubicLowerSolution
)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .cubic-moments "$out" cubic CubicLowerSolution -- \
  CubicSolution.checkedRange CubicSolution.checkedCritical CubicSolution.checkedNorm \
  CubicSolution.checkedCollisions CubicSolution.checkedTail CubicLowerSolution.checkedLower
python3 -I topics/ecdlp-plain-box/cubic-moments/lean/compare.py "$out/cubic/solution.ndjson"
```

For the independent finite computation run `python3 topics/ecdlp-plain-box/cubic-moments/verify_prefixes.py --max-prime 997` from the repository root. The [enumeration log](finite-check.txt) gives the counts by kind of check.

The [shared finite-counting modules](../../../shared/lean/finite-fiber-counts/) supply the character correlation, filtered pair counts, second-moment expansion and sixth-power fiber bound.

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

## Independent review and development build

A fresh agent wrote the first five statement definitions before inspecting either the argument or its implementation. The sixth was frozen separately before the reviewer received its proof. The reviewer rebuilt all six proof bridges on native Lean 4.33.1 and checked their axiom reports. Each used only `propext`, `Classical.choice` and `Quot.sound`. [Blind review and scope comparison](blind-review.md)

The [first stable build](https://github.com/ProgramComputer/open-math-research/actions/runs/48931649687) found a porting error in the correlation lemma. Lean 4.36.0's conversion tactic completed the equality before an explicit follow-up tactic. The revised line applies that tactic to any remaining goals, supporting both versions. The independently specified propositions and the mathematical argument are unchanged by this edit.

## Stable replay

At [research commit 2a9f682b](https://github.com/ProgramComputer/open-math-research/commit/2a9f682bab292dfc63bb4f30ff7f47aa6113213d), Lean 4.36.0 built the full development and both the official checker and Rust Nanoda accepted 16,989 declarations. The closed export SHA-256 is `79a7410830d40b9b15c2e27a66b418e195b6c6e0fe0474d9817fffd217b905ed`. All six theorem types exactly matched their independent statement constants. Each used only `propext`, `Classical.choice` and `Quot.sound`. [Hosted stable build and replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48931856420)

The checked roots are `CubicSolution.checkedRange`, `CubicSolution.checkedCritical`, `CubicSolution.checkedNorm`, `CubicSolution.checkedCollisions`, `CubicSolution.checkedTail` and `CubicLowerSolution.checkedLower`. The implementation counts solutions to the affine equation and proves the collision count for every allowed interval. [Independent recheck of the port](port-review.md)

## Publication replay

The [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/48932313949) at [commit 0fa1fdc8](https://github.com/ProgramComputer/open-math-research/commit/0fa1fdc8f64851052e78c1748ce72b8a5b254d32) rebuilt the reviewed sources and reproduced the complete research export byte for byte. Both kernels accepted all 16,989 declarations. All six axiom audits and exact statement comparisons passed.

## Archived proof sources

[Version DOI 10.5281/zenodo.25112612](https://doi.org/10.5281/zenodo.25112612) · [Verified main commit bd8cc37e](https://github.com/ProgramComputer/open-math-research/commit/bd8cc37ea3a6c527b05c5fa657c96085af097db4) · [Publication replay on that commit](https://github.com/ProgramComputer/open-math-research/actions/runs/48932561217)

The public ZIP contains the eight topic Lean sources and four imported shared Lean modules, with their repository-relative paths. An unauthenticated download matched the verified commit byte for byte for all twelve files. Its SHA-256 is `6512e29555a7803e9ed7b878359b9d0c886c3e960f24cf6ba7b48ea21109c48a`.

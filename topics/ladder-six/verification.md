# Verification of the cap-six disproof

[Six.original](lean/SixSolution.lean) proves [Six.originalClaim](lean/SixStatement.lean). Its three conjuncts assert failure to split over the reals, existence of a complex root with nonzero imaginary part, and the negation of the proposed classification. The separate statement imports graph definitions and mathlib only. Its positive-cap quantifier supplies the lower bound in $1\le s\le6$. The roots are enumerated in decreasing order, so the two strict inequalities use the larger ladder on the outside.

## Proof dependencies

* [Connectivity](lean/SixConnectivity.lean) equates construction by unions meeting at vertices with absence of a nontrivial incidence cut. [Component uniqueness](lean/SixUnion.lean) and the [finite sum identity](lean/SixSum.lean) identify packings with edge subsets whose components obey the cap.
* [Six.poly_output](lean/SixTransfer.lean) connects that sum to the two-site recurrence. [SixJet](lean/SixJet.lean) tracks scaled derivatives and [SixCalc](lean/SixCalc.lean) proves that the bounded table implements the recurrence. [Six.negative](lean/SixCalcRows.lean) checks all 88 steps in 22 groups by kernel reduction. No coefficient vector is assumed.
* [Laguerre’s inequality and the complex root implication](lean/SixLaguerre.lean) turn the negative sign into a nonreal root. [Six.violates](lean/SixSum.lean) specializes the proposed universal statement at cap six and length 89. Its distinct real roots would have total multiplicity equal to the degree.

## Reproduce on Linux

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the [shared manifest](../../shared/lean/publication/lake-manifest.json). From the repository root with a clean `.six` directory, run

```bash
bash topics/ladder-six/lean/prepare.sh
(cd .six && lake exe cache get && lake build SixSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .six "$out" six \
  SixSolution -- Six.original Six.witness Six.poly_output Six.connected_iff_noCut \
  Six.negative Six.laguerre Six.exists_nonreal_root Six.violates
python3 -I topics/ladder-six/lean/compare.py "$out/six/solution.ndjson"
python3 topics/ladder-six/independent.py
python3 topics/ladder-six/checkpoints.py
```

The [workflow](../../.github/workflows/ladder-six.yml) limits cache downloads to the imported modules. The [comparison](lean/compare.py) requires the exported type to be exactly the separately declared specification and checks that its definition occurs in the export. The [agent-assisted blind review](review.md) examines the mathematical meaning of this definition and reconstructs the instance independently.

## Checks

The local development build on Lean 4.33.1 passed. The audit of `Six.original`, `Six.witness`, `Six.poly_output` and `Six.connected_iff_noCut` reported only `propext`, `Classical.choice` and `Quot.sound`.

## Stable release

The [initial port](https://github.com/ProgramComputer/open-math-research/actions/runs/47648714885) stopped at a renamed strong-induction case in SixUnion. The fix names the binders without relying on the case label. The [second build](https://github.com/ProgramComputer/open-math-research/actions/runs/47648921486) checked the graph and sign but reached the elaborator recursion limit at the final implication. The [next attempt](https://github.com/ProgramComputer/open-math-research/actions/runs/47649186939) still exceeded the limit after separating a general lemma. A [larger recursion budget](https://github.com/ProgramComputer/open-math-research/actions/runs/47649400644) did not solve this. The final port proves an abstract implication, then applies it with the graph and sign definitions locally marked irreducible to prevent unnecessary expansion during elaboration. None of the failed builds count as evidence. The reviewer checked the port separately and found no change to the mathematical argument or statement.

The [stable build and replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47649655506) at [commit 3499b7cf](https://github.com/ProgramComputer/open-math-research/commit/3499b7cfa7e646747e38d515a285b99dfcdff30c) passed on December 6, 2026. Lean 4.36.0 was the latest stable release. Lean's default kernel and the independently implemented Rust Nanoda kernel (source `4c544ed4099c8227f07d5de77ad1e69fb0740a27`) accepted the same 49,968 declarations. The export SHA-256 was `91910f0e561ad89c6052b26a47fb0703a59baf0a8a4547b3727600eb544b1a52`.

Each of the eight roots listed in the command above depends only on `Classical.choice`, `Quot.sound` and `propext`. The export comparison passed for `Six.original : Six.originalClaim`. The workflow artifact contains the toolchain identifiers, both kernel logs, the comparison and the dependency summary. Both Python checks passed separately. The independent reconstruction counts 27,629 one-piece packings and obtains the same strict sign. The checkpoint generator reproduces the entire Lean arithmetic file byte for byte.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.24889257](https://doi.org/10.5281/zenodo.24889257) · [Verified main commit e722fb3a](https://github.com/ProgramComputer/open-math-research/commit/e722fb3ae43ef6bf70268db582041042c76db427) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47650171780)

The publication build checked 49,968 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `91910f0e561ad89c6052b26a47fb0703a59baf0a8a4547b3727600eb544b1a52`. The archive contains just the 18 checked Lean sources from this build. To restore the project, run the preparation command above at the verified commit and extract the archive into `.six/` with paths preserved. The downloaded public ZIP had SHA-256 `be41cd02c32f5933b9e0c7dfe035af002f50e5606d082a19eb3d7e870192f3ac`. All 18 files matched the verified commit byte for byte.

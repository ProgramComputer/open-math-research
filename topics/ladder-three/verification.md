# Verification of the three-edge ladder theorem

The [independent statement](lean/LadderStatement.lean) specifies a finite set containing every [legal board](lean/BoardSpec.lean) exactly once. A board lists its batches by starting column and the edges within a piece by increasing edge rank. Sorting two simultaneous starts top first makes the representation canonical. Each connected piece fits into four columns since it has at most three edges. The horizontal translation is the index of the batch. Every vertex has capacity one, and every site outside the board has capacity zero. This uses explicit rungs and rails instead of a graph library.

[Local geometry](lean/PackingGeometry.lean) proves that the edge catalogue is injective and exhaustive. [The board theorem](lean/Board.lean) proves that the global capacity condition agrees with frontier legality. [The endpoint](lean/LadderSolution.lean) proves that the image of the enumerator covers precisely these boards and preserves the exponent, then identifies the finite sum with the polynomial in the root induction. The conclusion records degrees, both root multisets, strict negativity, strict ordering and both inequalities for each gap. It assumes no recurrence.

## Reproduce the proof

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the [shared manifest](../../shared/lean/publication/lake-manifest.json). From the repository root on Linux run

```bash
bash topics/ladder-three/lean/prepare.sh
(cd .three && lake exe cache get && lake build LadderSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .three "$out" ladder \
  LadderSolution -- Ladder.original Ladder.all_ladders LadderThree.onBoard_iff \
  LadderThree.validPlacedEdges_iff LadderThree.Piece.edges_injective \
  LadderThree.Piece.edges_footprint LadderThree.packings_nodup
python3 -I topics/ladder-three/lean/compare.py "$out/ladder/solution.ndjson"
```

The [workflow](../../.github/workflows/ladder-three.yml) restricts dependency caching to imports. The preparation step applies the shared stable-release ports. Use a clean build directory, since the earlier two-edge theorem has a separate Lake project with overlapping module names. The export comparison requires the exact type of `Ladder.original` to be the constant `LadderStatement.claim` and checks the presence of its definition. Independent source review is necessary to check the meaning of that definition.

## Exact arithmetic and review

Run from this topic folder, with Python assertions enabled.

```sh
python3 checks/blind_exact.py
python3 checks/boundary.py
uv run --with sympy==1.14.0 python checks/transfer.py
uv run --with python-flint==0.9.0 python checks/certificate.py
```

All four programs passed on December 5, 2026 using the standard library and the indicated package versions. The graph reconstruction checks the cofactor and determinant before merging identical transfer rows. A separate implementation enumerates whole boards through length eight and checks the ten-lag identity on every coordinate. It reruns the multiplier calculation using standard-library polynomials. The main certificate checks all 45 multipliers, the final vector identity, the first 52 determinant intervals and 44 initial differences. The Lean proof separately verifies the identities by kernel reduction. Its zero-based index $i$ corresponds to $D_{i+1}$ and $E_{i+3}$ in the written proof.

The [initial blind review](blind-review.md) and [scope audit](scope-review.md) examined the first column-based statement. Both identified that the interpretation of the frontier in terms of whole-board disjointness was explained on paper. The additional modules `BoardSpec` and `Board` and the new finite-set proof in `LadderSolution` address this point. A [fresh blind review](board-review.md) checked the resulting statement and argument. All three reviews were agent-assisted. The formalization uses the canonical edge-list definition of a graph packing throughout.

## Build and replay

The development build on Lean 4.33.1 passed locally. The publication check uses the pinned stable release above.

The [first run](https://github.com/ProgramComputer/open-math-research/actions/runs/47515645485) passed for the earlier frontier-based endpoint. The [strengthened research build](https://github.com/ProgramComputer/open-math-research/actions/runs/47515919476) at [a0c4b3c2](https://github.com/ProgramComputer/open-math-research/commit/a0c4b3c24a0d2c47923bbea44c9b138520a1b700) passed on December 5, 2026. Lean 4.36.0 was the latest stable release. The official Lean kernel and the independently implemented Rust Nanoda kernel (source `4c544ed4099c8227f07d5de77ad1e69fb0740a27`) checked the same 19,206 exported declarations. The SHA-256 was `66e0f789cb3e93333b8488b994e0f697f5407678478e4ba0e05253eb7d437b71`.

The export comparison confirmed `Ladder.original : LadderStatement.claim`. Its dependency closure comprises 19,206 declarations and uses only `propext`, `Classical.choice` and `Quot.sound`. The same axiom restriction passed for the other six roots, including `LadderThree.onBoard_iff`. The workflow retains the axiom summary, tool versions, kernel logs and comparison result as its verification artifact.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.24861564](https://doi.org/10.5281/zenodo.24861564) · [Verified main commit a08e3af5](https://github.com/ProgramComputer/open-math-research/commit/a08e3af5f91aa55ac6c6954f1a8e3dbeff602438) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47517216734)

The publication build checked 19,206 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `66e0f789cb3e93333b8488b994e0f697f5407678478e4ba0e05253eb7d437b71`. The archive contains just the 19 checked Lean sources from this build, including the three required shared modules. To restore the project, run the preparation command above at the verified commit and extract the archive into `.three/` with paths preserved. These files match the staged sources byte for byte.

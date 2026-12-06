# Verifying strict interlacing without an edge cap

The [independent specification](lean/FreeStatement.lean) imports the [edge and packing definitions](../ladder-six/lean/SixGraph.lean) and mathlib. It sums one monomial per unordered packing directly, records both root multisets and degrees, and specifies the two strict inequalities at every gap in decreasing root order. [Free.original](lean/FreeSolution.lean) proves this proposition without hypotheses.

## Coverage

1. [FreeGraph](lean/FreeGraph.lean) takes a cap large enough for every subset and removes the cap tests by bounding the total active edge count. It uses the [graph transfer](../ladder-six/lean/SixTransfer.lean) and [packing-to-subset bijection](../ladder-six/lean/SixSum.lean). [FreeRec](lean/FreeRec.lean) proves the four-term recurrence, initial values, exact degree, positive leading coefficient and positive constant term.
2. [FreeOrbit](lean/FreeOrbit.lean) proves the stride-four recurrence in all six minor coordinates directly. [FreeInterval](lean/FreeInterval.lean) proves the integer sign test, [FreeTables](lean/FreeTables.lean) checks the subdivisions and [FreeFinite](lean/FreeFinite.lean) identifies every initial polynomial from the recurrence.
3. [FreePositive](lean/FreePositive.lean) propagates the determinant inequalities. [FreeBoundary](lean/FreeBoundary.lean) checks the moving endpoints and proves the ratio estimate at 105. The [root induction](../ladder-three/lean/LadderRoots.lean) then gives every length, including simplicity and strict orientation.

## Reproduce on Linux

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [shared manifest](../../shared/lean/publication/lake-manifest.json) fixes transitive revisions. Start from the repository root with a clean `.covered` directory.

```bash
bash topics/covered-ladder/lean/prepare.sh
(cd .covered && lake exe cache get && lake build FreeSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .covered "$out" covered \
  FreeSolution -- Free.original Free.allRows Free.poly_row Free.recPoly Free.orbit \
  Free.gap Free.boundary Six.connected_iff_noCut Six.poly_output
python3 -I topics/covered-ladder/lean/compare.py "$out/covered/solution.ndjson"
```

The [workflow](../../.github/workflows/covered-ladder.yml) downloads only the imported cache and builds all staged modules. The [preparation script](lean/prepare.sh) applies the shared stable ports, normalizes the visibility of a helper and removes an unrelated cap-three import from the coefficient arithmetic. The [type comparison](lean/compare.py) requires the definition of `CoveredStatement.claim` and checks that the exported theorem has exactly that type. [Independent agent-assisted blind review](review.md) checks its mathematical meaning.

## Build history

The local development build on Lean 4.33.1 passed, including the axiom audits for `Free.gap`, `Free.allRows` and `Free.original`.

The [first stable build](https://github.com/ProgramComputer/open-math-research/actions/runs/47679368456) failed because Lean renamed the strong induction case. The port uses `rename_i` to bind the same variables. This changes only the case syntax in the degree bound. The earlier run supplies no verification claim.

## Publication toolchain

The [stable build and replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47679593606) at [commit cbc1f7c4](https://github.com/ProgramComputer/open-math-research/commit/cbc1f7c4a20dc6bc4d9b268d6fbb70bfdb525089) passed on December 6, 2026. Lean 4.36.0 was the latest stable release. Lean's kernel and the independent Rust Nanoda kernel (source `4c544ed4099c8227f07d5de77ad1e69fb0740a27`) accepted the same 18,831 declarations. The export SHA-256 was `db5c61e444b8d3c88aa869ac43898f0f12dd05421db5595980dbd5779f2f70a7`.

Each of the nine audited theorems used only `Classical.choice`, `Quot.sound` and `propext`. The exported type matched `Free.original : CoveredStatement.claim`. The verification artifact contains both kernel logs, the axiom summary, toolchain identifiers and the comparison report.

## Independent reproduction

Run `uv run --with python-flint==0.9.0 python topics/covered-ladder/verify.py` with assertions enabled. The [independent checker](verify.py) reproduced the 32 initial rows, 25 orbit vectors and all 36 sign polynomials across 73 subintervals, as well as the boundary signs. It reconstructs the four-state transition and also enumerates every subset of the edges through five columns. Only its source-file lookup was adjusted for the repository directory layout.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.24899943](https://doi.org/10.5281/zenodo.24899943) · [Verified main commit 73a7b351](https://github.com/ProgramComputer/open-math-research/commit/73a7b351ff426dcaf02bca132067f1d5c61ce045) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47680099026)

The publication build checked 18,831 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `db5c61e444b8d3c88aa869ac43898f0f12dd05421db5595980dbd5779f2f70a7`. The archive contains just the 29 checked Lean sources from this build. To restore the project, run the preparation command above at the verified commit and extract the archive into `.covered/` with paths preserved. The downloaded public ZIP had SHA-256 `63e527903c924126c8eef8d36d00435eaec57a610949542b4298394b5d6f1031`. All 29 files matched the verified commit byte for byte.

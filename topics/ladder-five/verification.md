# Verifying the cap-five ladder theorem

[Five.original](lean/FiveSolution.lean) proves the [separate statement](lean/FiveStatement.lean) directly. It gives the degrees, complete root multisets with strict decreasing enumerations, negative signs and both gap inequalities. The statement imports [graph definitions](../ladder-six/lean/SixGraph.lean) and mathlib. It enumerates families of edge sets and imposes connectivity, vertex disjointness and the five-edge bound.

## Formal argument

1. [Graph transfer](../ladder-six/lean/SixTransfer.lean) and [connectivity](../ladder-six/lean/SixConnectivity.lean) apply to arbitrary caps. [FiveTransfer](lean/FiveTransfer.lean) implements the 26-state reduction. [FiveCert](lean/FiveCert.lean) checks the first 22 observation vectors, and [FiveRec](lean/FiveRec.lean) proves the recurrence and all initial values. [FiveDegree](lean/FiveDegree.lean) counts vertices to bound the number of pieces.
2. [FiveSeries](lean/FiveSeries.lean) proves propagation of a zero residual by Cayley–Hamilton on the exterior square. [FiveIdentities](lean/FiveIdentities.lean) supplies the recurrence identities for both strides. This justifies the [candidate lag lists](lean/FiveLags.lean) without assuming any determinant formula for them. Lean indexes the determinant in the written proof at $n+1$ by $n$.
3. [Radix](lean/Radix.lean) proves soundness of the packed integer tests. For sign tests on a polynomial with integer coefficients the code stores its value at $B=2^{w+1}$ and an upper bound on the sum of absolute coefficients. The bound must be below $B/2$. A negative low coefficient would give a residue in the upper half of the radix range. A mask checks the high bit of each digit, and a size check excludes untested digits. Removing the low digit and iterating proves nonnegativity. A nonzero low digit gives strict positivity even at zero. For identities, the [optimized encoding](optimization.md) uses $2^{w+1}+1{,}000{,}000{,}007$. A difference of mass below $2^w$ cannot vanish there unless each coefficient vanishes.
4. [FiveEval](lean/FiveEval.lean) connects this arithmetic to the row recurrence. [FivePatches](lean/FivePatches.lean), [FiveChecks](lean/FiveChecks.lean) and [FiveLagSigns](lean/FiveLagSigns.lean) turn sign checks into real inequalities. [FivePropagate](lean/FivePropagate.lean) and [FiveGap](lean/FiveGap.lean) extend them to all lengths. [FiveBoundary](lean/FiveBoundary.lean) supplies the endpoint signs for [root induction](../ladder-three/lean/LadderRoots.lean).

## Reproduction

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the [shared manifest](../../shared/lean/publication/lake-manifest.json). From the repository root on Linux with a clean `.five` directory, run

```bash
bash topics/ladder-five/lean/prepare.sh
(cd .five && lake exe cache get && LEAN_NUM_THREADS=1 lake build FiveSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .five "$out" five \
  FiveSolution -- Five.original Five.allRows Five.recF Five.F_initial Five.degree \
  Five.Packed.gap Five.boundary Five.determinant_recurrence Five.propagate_positive \
  Six.connected_iff_noCut Six.poly_output
python3 -I topics/ladder-five/lean/compare.py "$out/five/solution.ndjson"
uv run --with python-flint==0.9.0 python topics/ladder-five/verify.py
```

The [preparation script](lean/prepare.sh) stages the shared ports, normalizes helper visibility and removes the unrelated cap-three data import from the polynomial arithmetic. The [workflow](../../.github/workflows/ladder-five.yml) limits cache downloads to imported modules. The [type check](lean/compare.py) requires the definition of `CapFiveStatement.claim` and the exported theorem to have exactly that type.

## Independent checks

An [independent blind agent](review.md) compared the statement with the original graph definitions and checked the mathematical proof. The [independent checker](independent_check.py) used 41 oriented states and enumerated all edge subsets through seven columns. Both checkers verified all 2,334 polynomial signs and the endpoint tests. Run the second checker from the repository root with

```bash
uv run --with python-flint==0.9.0 python topics/ladder-five/independent_check.py
uv run --with python-flint==0.9.0 python topics/ladder-five/optimization_check.py
```

[FiveInitialResidual](lean/FiveInitialResidual.lean) partitions the initial 210 residuals into thirty batches of seven. For the stride-two recurrence, [FiveStrideCertificate](lean/FiveStrideCertificate.lean) checks all 421 coefficients in the product of the monic annihilator with its reflection. [FiveStride](lean/FiveStride.lean) evaluates the identity at the forward shift. [FiveBlocks](lean/FiveBlocks.lean) splits homogeneous polynomial evaluations into shorter lists to reduce intermediate integer sizes.

## Build history

The [initial stable build](https://github.com/ProgramComputer/open-math-research/actions/runs/48545503350) checked the graph transfer and recurrence but stopped at a recursion limit in the boundary argument and unfinished coefficient identities in the stride proof. The update specifies the common minuend explicitly and uses natural-number subtraction bounds and the current mathlib lemma for coefficients of sums. These were formal proof obligations. The integer certificate is unchanged.

The [second run](https://github.com/ProgramComputer/open-math-research/actions/runs/48546563994) passed the boundary and reflected product checks before the hosted runner lost contact. The cause was not established. The next revision changed the identity encoding, divided the reflected product into twelve batches and reduced the residual batch size to seven. The [review addendum](optimization.md) explains why this preserves the mathematical argument. The seven batches mentioned in the earlier review describe the earlier implementation.

## Stable build

The [stable verification run](https://github.com/ProgramComputer/open-math-research/actions/runs/48567182184) at [commit f5aeef0e](https://github.com/ProgramComputer/open-math-research/commit/f5aeef0ea630a2fdcfaaeaf9b773365ecca7bb15) passed. Lean 4.36.0 was the latest stable release. Lean's kernel and the independent Rust implementation Nanoda at `4c544ed4099c8227f07d5de77ad1e69fb0740a27` accepted the same 21,987 declarations. The SHA-256 of the export was `bcd061e8e8029acaa2e706a99f6969bb92b78b3d86ba1454f30fcc8ee5edc306`.

The axiom audit of the eleven roots listed above found only `Classical.choice`, `Quot.sound` and `propext`. The exported theorem had exactly the type `Five.original : CapFiveStatement.claim`. The workflow artifact includes the toolchain identifiers, axiom summary, comparison result and both kernel logs.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.25062069](https://doi.org/10.5281/zenodo.25062069) · [Verified main commit 4df82ce8](https://github.com/ProgramComputer/open-math-research/commit/4df82ce87188dfead88689ca8e277a4abda94717) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48578869653)

The publication build checked 21,987 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `bcd061e8e8029acaa2e706a99f6969bb92b78b3d86ba1454f30fcc8ee5edc306`. The archive contains just the 43 checked Lean sources from this build. To restore the project, run the preparation command above at the verified commit and extract the archive into `.five/` with paths preserved. The downloaded public ZIP had SHA-256 `24a84de931174d7805a470f531cdd73f6ef16ea7d0a2e197c6969972de41a75a`. All 43 files matched the verified commit byte for byte.

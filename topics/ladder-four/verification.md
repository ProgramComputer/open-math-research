# Verifying the cap-four ladder theorem

[Four.original](lean/FourSolution.lean) proves the [separate statement](lean/FourStatement.lean) directly. It gives the degrees, complete root multisets with strict decreasing enumerations, negative signs and both gap inequalities. The statement imports [graph definitions](../ladder-six/lean/SixGraph.lean) and mathlib. It enumerates families of edge sets and imposes connectivity, vertex disjointness and the four-edge bound.

## Formal argument

1. [Graph transfer](../ladder-six/lean/SixTransfer.lean) and [connectivity](../ladder-six/lean/SixConnectivity.lean) apply to arbitrary caps. [FourTransfer](lean/FourTransfer.lean) implements the 19-state reduction. [FourCert](lean/FourCert.lean) checks the first 16 observation vectors, and [FourRec](lean/FourRec.lean) proves the recurrence and all initial values. [FourDegree](lean/FourDegree.lean) counts vertices to bound the number of pieces.
2. [FourSeries](lean/FourSeries.lean) proves propagation of a zero residual by Cayley–Hamilton on the exterior square. [FourIdentities](lean/FourIdentities.lean) checks 105 consecutive residuals for each stride. This justifies the [candidate lag lists](lean/FourLags.lean) without assuming any determinant formula for them. Lean indexes the determinant in the written proof at $n+1$ by $n$.
3. [Radix](lean/Radix.lean) proves soundness of the packed integer tests. For a polynomial with integer coefficients the code stores its value at $B=2^{w+1}$ and an upper bound on the sum of absolute coefficients. The bound must be below $B/2$. A negative low coefficient would give a residue in the upper half of the radix range. A mask checks the high bit of each digit, and a size check excludes untested digits. Removing the low digit and iterating proves nonnegativity. A nonzero low digit gives strict positivity even at zero. The same size bound makes equality at the radix decisive for identities.
4. [FourEval](lean/FourEval.lean) connects this arithmetic to the row recurrence. [FourPatches](lean/FourPatches.lean), [FourChecks](lean/FourChecks.lean) and [FourLagSigns](lean/FourLagSigns.lean) turn sign checks into real inequalities. [FourPropagate](lean/FourPropagate.lean) and [FourGap](lean/FourGap.lean) extend them to all lengths. [FourBoundary](lean/FourBoundary.lean) supplies the endpoint signs for [root induction](../ladder-three/lean/LadderRoots.lean).

## Reproduction

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the [shared manifest](../../shared/lean/publication/lake-manifest.json). From the repository root on Linux with a clean `.four` directory, run

```bash
bash topics/ladder-four/lean/prepare.sh
(cd .four && lake exe cache get && LEAN_NUM_THREADS=2 lake build FourSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .four "$out" four \
  FourSolution -- Four.original Four.allRows Four.recF Four.F_initial Four.degree \
  Four.Packed.gap Four.boundary Four.determinant_recurrence Four.propagate_positive \
  Six.connected_iff_noCut Six.poly_output
python3 -I topics/ladder-four/lean/compare.py "$out/four/solution.ndjson"
uv run --with python-flint==0.9.0 python topics/ladder-four/four_intervals.py
uv run --with python-flint==0.9.0 python topics/ladder-four/review_enumerate.py
```

The [preparation script](lean/prepare.sh) stages the shared ports, normalizes helper visibility and removes the unrelated cap-three data import from the polynomial arithmetic. The [workflow](../../.github/workflows/ladder-four.yml) limits cache downloads to imported modules. The [type check](lean/compare.py) requires the definition of `CapFourStatement.claim` and the exported theorem to have exactly that type.

## Independent checks

The [blind agent-assisted review](review.md) covered the mathematical argument and inspected the Lean statement. The [independent enumeration](review_enumerate.py) agreed at every coefficient through seven columns. The [integer checker](four_intervals.py) reconstructed all 962 interval tests and the endpoint signs using python-flint 0.9.0. The development build on Lean 4.33.1 checked the endpoint with only `propext`, `Classical.choice` and `Quot.sound`.

## Build history

During development, the small-interval proof attempted a closed decision on a term containing the variable index of a bound. Simplifying the index-independent denominators resolved the error. Using the existing graph predicate `Six.Small 4` and increasing the elaboration limit kept Lean from unfolding a large expression in the final implication. The [reviewer](review.md) checked the equivalence of the definitions.

The [first stable run](https://github.com/ProgramComputer/open-math-research/actions/runs/48498906554) reached the recursion limit during positivity elaboration in FourPropagate. This was a porting failure. The amended proof keeps the lag definition locally irreducible during that induction and supplies the two subgoals directly. The mathematical argument and the four intervals are unchanged.

The [second stable run](https://github.com/ProgramComputer/open-math-research/actions/runs/48499330854) included the small-interval and statement changes and reproduced the same recursion limit before the positivity edit. Neither unsuccessful run counts as verification.

## Stable build

The [stable verification run](https://github.com/ProgramComputer/open-math-research/actions/runs/48499824219) at [commit b8adbd2d](https://github.com/ProgramComputer/open-math-research/commit/b8adbd2d76ae43be926d0c6a983735e6e7397c19) passed. Lean 4.36.0 was the latest stable release. Lean's kernel and the independent Rust implementation Nanoda at `4c544ed4099c8227f07d5de77ad1e69fb0740a27` accepted the same 21,350 declarations. The SHA-256 of the export was `e8b346fded316323c1d5e617b22f9e2c2856f96dffba0a930d6d087b9a24c808`.

The axiom audit of the eleven roots listed above found only `Classical.choice`, `Quot.sound` and `propext`. The exported theorem had exactly the type `Four.original : CapFourStatement.claim`. The workflow artifact includes the toolchain identifiers, axiom summary, comparison result and both kernel logs.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.25040344](https://doi.org/10.5281/zenodo.25040344) · [Verified main commit 47b4fcfd](https://github.com/ProgramComputer/open-math-research/commit/47b4fcfd4cc7ac1a125d482ad1d6ca6e5781f893) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48502459069)

The publication build checked 21,350 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `e8b346fded316323c1d5e617b22f9e2c2856f96dffba0a930d6d087b9a24c808`. The archive contains just the 39 checked Lean sources from this build. To restore the project, run the preparation command above at the verified commit and extract the archive into `.four/` with paths preserved. The downloaded public ZIP had SHA-256 `0008fb30a0e6f17cb6c8dfbe28eb5f35bbe1210ad98517ba5d445e381e822a3c`. All 39 files matched the verified commit byte for byte.

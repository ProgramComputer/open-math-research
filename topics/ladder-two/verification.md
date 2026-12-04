# Ladder verification

The [separately specified claim](lean/LadderStatement.lean) uses a finite set of all legal packings at each length. Its weight is the length of the flattened sequence of batches. Strictly decreasing lists of actual negative roots record both complete root multisets, both degrees and the two strict inequalities for each old root. [Theorem and comparison](lean/LadderSolution.lean)

The encoding orders pieces by the column of their leftmost vertex, then by row in that column. Since every piece consists of at most two connected edges it fits in three consecutive columns. [PackingGeometry](lean/PackingGeometry.lean) verifies the nine one- and two-edge possibilities, footprints, absence of duplicate encodings and equivalence between enumeration and legality. [PackingRecurrence](lean/PackingRecurrence.lean) derives the scalar recurrence from these packings. The formalization uses this intrinsic grid representation throughout.

## Reproduction

Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The preparation step stages the shared modules with the checked ports from [the pinned project](../../shared/lean/publication/). From a clean checkout at repository root run

```sh
bash topics/ladder-two/lean/prepare.sh
(cd .ladder && lake exe cache get && lake build LadderSolution)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .ladder "$out" ladder \
  LadderSolution -- Ladder.original Ladder.all_ladders LadderTwo.validPlacedEdges_iff \
  LadderTwo.Piece.edges_injective LadderTwo.Piece.edges_footprint LadderTwo.packings_nodup
python3 -I topics/ladder-two/lean/compare.py "$out/ladder/solution.ndjson"
```

The [workflow](../../.github/workflows/ladder.yml) limits cache downloads to imports. The export comparison requires the type of `Ladder.original` to be the constant `LadderStatement.claim` and checks that its definition is present. Lean also proves the equality between the finite-set sum and the polynomial computed by the recurrence.

## Independent arithmetic

Run from this topic directory with assertions enabled.

```sh
uv run --with python-flint==0.9.0 python checks/certificate.py
uv run --with python-flint==0.9.0 python checks/blind-check.py
uv run --with python-flint==0.9.0 --with sympy==1.14.0 python checks/review-check.py
(cd lean && uv run --with python-flint==0.9.0 python ../checks/generate.py)
git diff --exit-code -- lean
```

The first three calculations passed on December 4, 2026. The fourth reproduced the four generated modules byte for byte. Python produces proposed coefficient lists. Lean proves their polynomial identities by list arithmetic and kernel reduction. In particular [the orbit identities](lean/LadderOrbit.lean) replace the characteristic polynomial calculation with explicit identities on the fifteen minors. [The induction](lean/LadderPositive.lean) uses zero-based determinant indices and propagates the difference inequality from index 7, two rows earlier than required in the written argument.

## Kernel and axiom results

[Hosted audit 47346590705](https://github.com/ProgramComputer/open-math-research/actions/runs/47346590705) at [6e349075](https://github.com/ProgramComputer/open-math-research/commit/6e349075571b103bd30f63315243881e2ddef789) passed on December 4, 2026. Lean 4.36.0 was the latest stable release at the check. The only axioms of both `Ladder.original` and `Ladder.all_ladders` were `propext`, `Classical.choice` and `Quot.sound`. Lean’s default checker and independent Rust Nanoda (bundled revision `4c544ed4099c8227f07d5de77ad1e69fb0740a27`) accepted the same export of 18,629 declarations. The exported type matched the independently specified claim. The export SHA-256 was `ee811707bd2e0e4ad5257196ab79d74100c212577684e313cca7ff3561e603b2`. The identical shared endpoint source subsequently moved to [shared/lean](../../shared/lean/Endpoint.lean).

The [blind mathematical review](blind-review.md) preceded the Lean build. A [separate agent-assisted review](formal-review.md) examined the formal definition and proof. No human peer review is claimed.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.24834377](https://doi.org/10.5281/zenodo.24834377) · [Verified main commit a9a36679](https://github.com/ProgramComputer/open-math-research/commit/a9a36679574807ea44fcd9aed040ed1374ca43af) · [Publication audit](https://github.com/ProgramComputer/open-math-research/actions/runs/47347746774)

The first publication attempt compiled the theorem but the older replay script on main did not accept a list of modules and theorems. Including the reviewed checker interface fixed the invocation. The publication audit then passed both kernels, the three-axiom check and the exact target comparison. The shared sign lemma is private on main. The 17 archived Lean files use the publication build’s version of that dependency. The export contained 18,629 declarations with SHA-256 `ee811707bd2e0e4ad5257196ab79d74100c212577684e313cca7ff3561e603b2`.

The archive contains only Lean sources. To reconstruct the project, run the preparation command above at the verified commit and extract the archive into `.ladder/` with paths preserved. The resulting source files match those staged by the preparation script.

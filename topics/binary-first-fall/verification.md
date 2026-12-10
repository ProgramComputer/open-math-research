# Verification of first fall sharpness

The [statement](lean/KWGraded.lean) uses filtered representatives of the graded multiplication map and the trivial syzygy module. The [proof](lean/KWProof.lean) gives the least degree. The [quadratic resultant](lean/Corner.lean) is defined by the division-free Poisson expansion. The [recursive identity](lean/CornerResultant.lean) and [substitution](lean/KWBridge.lean) check its normalization and input interpretation. No separate Sylvester determinant implementation is assumed.

The [blind agent-assisted review](review.md) checked the mathematics and the formal scope.

## Reproduce the check

From the root of a fresh checkout, use the [shared manifest](../../shared/lean/publication/lake-manifest.json) and [release workflow](../../.github/workflows/binary-first-fall.yml). The pins are Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the independent Rust Nanoda checker at `4c544ed4099c8227f07d5de77ad1e69fb0740a27`. The workflow uses the official Ubuntu release executables.

```bash
bash topics/binary-first-fall/lean/prepare.sh
(cd .kw && lake exe cache get && lake build KWProof)
out=$(mktemp -d)
bash shared/lean/publication/replay-kernel.sh .kw "$out" kw KWProof -- Semaev.sharp_first_fall Semaev.exact_bound Semaev.original Semaev.first_fall_powers Semaev.index_scale Semaev.graded_criterion Semaev.trivial_below Semaev.least_fall Semaev.descended_apply Semaev.leDeg_iff_mem_squarefreeSpan Semaev.fold_eq_poisson_product Semaev.fold_two Semaev.fold_corner Semaev.leading_error Semaev.conjugate_independence Semaev.window_separator Semaev.coordinate_transfer Semaev.linear_fall
python3 -I topics/binary-first-fall/lean/compare.py "$out/kw/solution.ndjson"
python3 -I topics/binary-first-fall/check.py
```

## Evidence

The [research build](https://github.com/ProgramComputer/open-math-research/actions/runs/48603160722) of [commit f4dee920](https://github.com/ProgramComputer/open-math-research/commit/f4dee920bf3043fbb75dcaec063cd9e5a67625c7) passed. The Lean kernel and Nanoda checked the same 22,103 declarations. The closed export SHA-256 was `d1caec5e4ca9fe45510b7acc6827149d03f02da75581abdcc29a829ed7624207`. All 18 audited declarations used only axioms from `propext`, `Classical.choice` and `Quot.sound`. The [comparison](lean/compare.py) looked up the exported theorem types and required the definitions of their separately specified claims.

| Exported theorem | Required type |
|---|---|
| [Semaev.sharp_first_fall](lean/KWProof.lean) | [Semaev.Attainment](lean/KWGraded.lean) |
| [Semaev.exact_bound](lean/KWEnd.lean) | [Semaev.ExactBound](lean/KWExact.lean) |
| [Semaev.original](lean/KWSolution.lean) | [Semaev.Sharpness](lean/KWStatement.lean) |

The first theorem takes the minimum after quotient by the trivial syzygy module. The second checks the minimum in the range before those generators occur. The third gives independent leading equations and the linear witness. The stronger polynomial-basis statement is `Semaev.first_fall_powers` together with `Semaev.graded_criterion`. The [squarefree span lemma](lean/BooleanSpan.lean) identifies the Boolean filtration. The result uses the division-free quadratic expansion as the definition of the resultant. The generic product identity is checked under Vieta’s equations. The [proof](proof.md) explains why this definition agrees with the usual resultant even at degenerate specializations.

The [Python regression](check.py) uses the four-by-four Sylvester determinant directly. For each field degree from four through seven it checks three pairs of parameters at order three and input dimension four, enumerating all 4,096 assignments per pair. All twelve systems had full leading rank and first fall seven. Lean consumes no computed table.

## Published source archive

[Zenodo version DOI 10.5281/zenodo.25064285](https://doi.org/10.5281/zenodo.25064285) · [Verified main commit 9cdc7d20](https://github.com/ProgramComputer/open-math-research/commit/9cdc7d20da3b5b26a31a143d307d9d29faaa03fd) · [Publication replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48604096362)

The publication build checked 22,103 declarations with Lean and Nanoda and passed the axiom and statement checks. Its export SHA-256 was `d1caec5e4ca9fe45510b7acc6827149d03f02da75581abdcc29a829ed7624207`. The archive contains just the 21 checked Lean sources from this build. To restore the project, run the preparation command above at the verified commit and extract the archive into `.kw/` with paths preserved. The downloaded public ZIP had SHA-256 `b5f78088170799510d880fede004f9b4d031d87dafd0854e07585d987ebd25de`. All 21 files matched the verified commit byte for byte.

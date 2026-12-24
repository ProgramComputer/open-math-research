# Verification of the general triangle-cover estimates

24 December 2026. Theorem 5 in [the paper](paper.pdf#page=8) gives $344\tau\le913\nu$ and an additive refinement. The mathematical result is partial progress on Tuza’s conjecture. Its formal coverage is **🟨 Partial Lean**.

## Reproduce the checks

Use a clean checkout with Bash, Git, Python 3.10 or later, Tectonic 0.17.0 and [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1). Run from the repository root with Python assertions enabled. Internet access is needed for the citation checks and the first Tectonic build.

1. Run the manuscript check. It verifies the reviewed hashes, scoped language, citations, links and byte-identical clean output.

```sh
python3 shared/manuscripts/check.py --links --build topics/tuza/uniform-bound/paper.tex
```

2. Check the exact linear identities on the standard basis, the earlier numerical obstruction, the excess table and the directed graphs.

```sh
python3 -B topics/tuza/uniform-bound/dual/verify.py
python3 -B topics/tuza/uniform-bound/dual/switches.py
```

3. Rebuild the six declarations in a temporary directory and audit their axioms.

```sh
bash topics/tuza/uniform-bound/lean/verify.sh
```

All three steps passed locally. All four cited URLs returned HTTP 200. The matching nine-page PDF was inspected for layout. The linear check tests 17 basis vectors and 13,514 integer points attaining $215/81$ in the earlier relaxation. All violate the additional cover inequality. The second checker tests all 50,069 loopless partial maps on one through six labelled vertices. The minimum over maps of the maximum total excess is respectively 2, 4, 5, 7, 9 and 10. These are regression checks. The proof for every size is in §6.

## Lean scope

The [pin](lean/lean-toolchain) is the latest stable version checked on 24 December 2026, Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36. These [lemmas](lean/UniformBound.lean) import Init only. They use no mathlib. The [audit](lean/Audit.lean) reported only propext, Classical.choice and Quot.sound for each declaration.

| Declaration in TuzaUniform | Checked conclusion |
|---|---|
| fiveVertices | Every triangle-free relation on five vertices has a triple with at most one pair. |
| starRate | The stated coloring count for at most three partners meets its budget. |
| groupImprovement | Each of the three local cost bounds saves at least one eighth. |
| residualGain | The first strengthened coloring inequality implies $g\ge z_{\ast}$. |
| fromCounts | The specified counts and earlier inequalities imply $81t\le215k$. |
| fromSwitches | The graph count hypotheses including the switch inequality imply $344t\le913k$ and retain weights 25 and 103 on the two integer savings. |

In the final declaration cTwice is $2C$, and f1 and f2 may be set to $g-z_{\ast}$ and $L-z_{\ast}$. These are integer slacks. The proof that every graph supplies the counts, the coverage and probabilities, the switch construction and the moment estimate are outside this formalization. No end-to-end theorem, independent kernel replay or Zenodo proof archive is claimed for this result.

## External dependency

We independently reproduced [AaKanrui’s supplied proof](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza) at dafa2cb67fde0e1308f706c8b42c87e2c7840f61 on [a clean Linux runner](https://github.com/ProgramComputer/open-math-research/actions/runs/51547287466/job/159310450044). Its own pin is Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. On x86-64 Ubuntu with Git, Bash, curl, zstd, tar and a C toolchain run the [pinned script](https://github.com/ProgramComputer/open-math-research/blob/527f5a9a4a10bab5a18c946edbf3cb180984fbdb/topics/tuza/external/kanrui/check.sh). It runs lake exe cache get, lake build and lake env lean Audit.lean inside the pinned Tuza directory.

Tuza.triangle_cover_bound, Tuza.certificate_realization and Tuza.bound_iff_clique_witnesses passed with the same three standard axioms. The graph theorem quantifies over every finite simple graph. The witness version uses pairwise intersections of at most one vertex among three-cliques, and deletion of graph edges leaving no three-clique. These express edge-disjoint triangles and a cover in the original sense. The external theorem proves the coefficient $624/235$ only.

## Review

All reviews were agent-assisted. They are independent mathematical checks, with no claim of journal peer review.

* [Blind initial argument review](argument-review.md) and [fresh manuscript reading](group-review.md) checked the $215/81$ calculation. We fixed one face-score maximizer before grouping, specified the selector interface and added the count of unpaired roots. The bibliography now points to the actual source files.
* [Moment and integrated manuscript review](moment-review.md) checked the list budgets before unions, both moment bounds and the final coefficient. We corrected the Song citation, identified defective roots and made the uniform bound on the number of colors tested explicit.
* [Independent switch review](port-review.md) checked the strengthened cover, the shared-side purchase, the directed components and the combination with the earlier proof. We clarified that a one-gate contact contains exactly one gate in total. Equation (5) and the final proof use both coloring slacks after the same saving.

The earlier reports describe the drafts they reviewed. The sixth Lean lemma extends the first five by checking the coefficient deduction of Theorem 5.

## Scope update on 24 December 2026

The [two-stage repair](../joint-repair/README.md) now formalizes and extends the switch construction. The additive estimate here still has partial coverage. A [separate review](../joint-repair/comparison/shi-short-review.md) of an earlier working paper shared by Ruilin Shi checks a stronger numerical bound by a different method. The [reported coefficient of 3462/1411](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex#L4522-L4541) remains pending independent verification.

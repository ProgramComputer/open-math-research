# Verification of the line-network disproof

## Claim and scope

[`EV.resolution`](lean/EResolution.lean) proves [`EV.Counterexample`](lean/EQuestion.lean), an existential violation of [Definition 6.1 and the conjecture that follows it](https://arxiv.org/pdf/2004.05637v1#page=12). A separate agent wrote this statement from the source before the proof. We fixed its export before checking the solution. The theorem requires positive integral populations ordered componentwise and a strict rate increase somewhere. The concrete witnesses increase every count and reverse the comparison at the last station.

1. [The specification](lean/EQuestion.lean) expands the [original subtree equations (2.1)–(2.6)](https://arxiv.org/pdf/2004.05637v1#page=5) on the three-load path with one class and unit resistance and reactance. Positive diagonals make the determinant conditions equivalent to positive semidefiniteness and determinant zero equivalent to rank one.
2. [ERoot](lean/ERoot.lean) constructs the nonnegative square root by completeness. [EDeriv](lean/EDeriv.lean) proves both derivative formulas by difference quotients and the infinite marginal utility at zero. No regularity assumption on the chosen utility is left open.
3. [ESupport](lean/ESupport.lean) derives the three load identities and the supporting inequalities. [EResolution](lean/EResolution.lean) checks the two feasible profiles, global optimality and uniqueness of rates against all real competitors in both programs. No numerical solver, external certificate or general relaxation theorem is needed.

The [infinite family in Corollary 3](paper.pdf#page=3) is on paper only. The disproof needs just Theorem 1.

## Clean build and kernel replay

Use a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../.github/workflows/ev-line.yml) also checks the stable release download against a pinned digest.

1. Start at the repository root. Choose a new output path and run the [verification driver](lean/verify.sh). It uses the [shared release environment](../../shared/lean/release-4.37.1/environment.sh) and treats warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/ev-line/lean/verify.sh "$out"
```

Expect `PASS EV.resolution : EV.Counterexample, Lean, Nanoda and Lean4Lean.` The driver compiles the independent specification and exports the statement before compiling the other four modules. It compares the exact prefix, checks the type, axioms and reachable declarations with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

```sh
cmp topics/ev-line/statement.txt "$out/statement.log"
cmp topics/ev-line/export.json "$out/summary.json"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 27 December 2026 the latest stable Lean release was 4.37.1. A fresh macOS arm64 build with warnings treated as errors used a sparse dependency cache. One local tree retained Git metadata at the specified mathlib revision and the other did not. The Linux workflow checks the pinned revisions and compares both exported records.

The [statement](statement.txt) matched the first 29,746,400 bytes of the joint export. The [closure check](export.json) found exactly 8,971 reachable declarations and the three standard axioms `propext`, `Classical.choice` and `Quot.sound`, matching `#print axioms EV.resolution`. Lean accepted the export, Nanoda checked 8,971 declarations with no errors and Lean4Lean reported 8,183 checked declarations. These are the counts reported by the tools.

## Independent review

The [reconstruction](review/reconstruction.md) recovers both sets of optimal rates without using the formal proof. A separate [blind reviewer](blind-review.md) checked the manuscript, readability, original question and formal coverage. Both reviews were agent-assisted. The two [rational checks](README.md#reproduce-the-checks) passed, giving the exact ratio $1936/1521$ and difference $6640/20449$.

The [pinned research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52130113003) reproduced both export records on Linux at [research commit c3454e77e7fd11b27b342520254781aa8133e790](https://github.com/ProgramComputer/open-math-research/commit/c3454e77e7fd11b27b342520254781aa8133e790). The five Lean files and the checker workflow are unchanged in the publication package.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25691081](https://doi.org/10.5281/zenodo.25691081) contains all 5 checked Lean files from [commit 7b28732](https://github.com/ProgramComputer/open-math-research/commit/7b287326da1567d89d2d54f94746fb54e8a87a83). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/52130113003) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/52130384565) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `7b36668f1c2dced249080394aeff8c3c0f7cb6d0d658d4da784a65a791187842`. The [independent archive review](archive-review.md) matched all 5 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 5 Lean files with the sources in `topics/ev-line/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

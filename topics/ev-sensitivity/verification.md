# Verification of the AC charging sensitivity counterexample

## Statement and proof

[`Sens.resolution`](lean/LResolution.lean) proves [`Sens.Counterexample`](lean/LQuestion.lean), the negation of the two-point estimate in the [journal question following Lemma 3.1](https://ris.utwente.nl/ws/portalfiles/portal/283186164/stsy.2021.0084.pdf#page=9) for a specific allowed network. A separate agent wrote the [formal specification](lean/spec.md) from the original equations before seeing the argument. We exported it independently before checking the proof against it.

1. The specification uses positive real populations, the four power balances with losses, caps, squared voltage limits, positive semidefinite edge blocks and the aggregate form of the original objective. An optimal witness has rank one on each edge and the same aggregate is uniquely optimal against all real competitors in the relaxation.
2. Three [existing utility modules](../ev-line/lean/) supply the definition of admissibility, the real square root and the proofs of strict increase, strict concavity, both derivatives and infinite marginal utility at zero. The proof uses no prior line-network result. [LUtility](lean/LUtility.lean) bounds utility gains by supporting prices, including at charging caps.
3. [LSupport](lean/LSupport.lean) eliminates the loads and proves the global support inequality from the determinant bounds. [LFamily](lean/LFamily.lean) verifies both parameter families. [LBounds](lean/LBounds.lean) gives input distance at most $2010t^2$ and output distance greater than $t/10$ for $0\lt t\le1/100$.
4. The final theorem constructs both inputs for every positive radius and proposed Lipschitz constant. The sum norm and maximum norm are equivalent in four coordinates. This is an end-to-end disproof of the journal conjecture. The matching exponent, general upper bound and auxiliary multiplier discussion in the manuscript have paper proofs only.

## Clean build and kernel replay

Use a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../.github/workflows/ev-sensitivity.yml) also checks the stable release download against a pinned digest.

1. Start at the repository root. Choose a new output path and run the [verification driver](lean/verify.sh). It uses the [shared release environment](../../shared/lean/release-4.37.1/environment.sh) and treats warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/ev-sensitivity/lean/verify.sh "$out"
```

Expect `PASS Sens.resolution : Sens.Counterexample, Lean, Nanoda and Lean4Lean.` The driver compiles the independent specification and exports the statement before compiling the remaining seven modules. It compares the exact prefix, checks the type, axioms and reachable declarations with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

```sh
cmp topics/ev-sensitivity/statement.txt "$out/statement.log"
cmp topics/ev-sensitivity/export.json "$out/summary.json"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 28 December 2026 the latest stable Lean release was 4.37.1. A fresh macOS arm64 build with warnings treated as errors used a sparse dependency cache. One local tree retained Git metadata at the specified mathlib revision and the other did not. The Linux workflow checks the pinned revisions and compares both exported records.

The [statement](statement.txt) matched the first 29,742,084 bytes of the joint export. The [closure check](export.json) found exactly 9,059 reachable declarations and the three standard axioms `propext`, `Classical.choice` and `Quot.sound`, matching `#print axioms Sens.resolution`. Lean accepted the export, Nanoda checked 9,059 declarations with no errors and Lean4Lean reported 8,273 checked declarations. These are the counts reported by the tools.

A second local build from an empty output directory compiled all nine modules and reproduced both uncompressed exports byte for byte. For the formal source closure the build driver takes `EQuestion.lean`, `ERoot.lean` and `EDeriv.lean` from the sibling topic and six files from this one. The workflow monitors all nine sources.

## Independent review

The [reconstruction](review/reconstruction.md) obtained the prices from the subtree balances and checked the polynomial bounds with rational arithmetic. The [blind review](blind-review.md) checked the anonymous manuscript, readability and formal scope. Both reviews were agent-assisted. The two [Python checks](README.md#reproduce-the-checks) passed. The five-page PDF was rebuilt with Tectonic and inspected after rendering each page with Poppler.

The [pinned research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52323186024) reproduced both export records on Linux at [research commit 127b06b3addd527a2d620ab6a2e292f743e81540](https://github.com/ProgramComputer/open-math-research/commit/127b06b3addd527a2d620ab6a2e292f743e81540). The six topic modules, three imported Lean files and the checker workflow are unchanged in the publication package.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25721152](https://doi.org/10.5281/zenodo.25721152) contains all 9 checked Lean files from [commit f880749](https://github.com/ProgramComputer/open-math-research/commit/f880749152521ca7923fe6c3755eaacba345b5e3). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/52323186024) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/52323684152) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `b5b889ff8cc63f10b735371667c92b60dbad462287732785dde035c53422c70f`. The [independent archive review](archive-review.md) matched all 9 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 9 Lean files with the six sources in `topics/ev-sensitivity/lean/` and the three imported files in `topics/ev-line/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

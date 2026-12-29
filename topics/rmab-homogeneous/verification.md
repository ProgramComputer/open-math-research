# Verification of the fixed homogeneous bandit counterexample

## Claim

[FixedArm.resolution](lean/FixedResolution.lean) proves [FixedArm.Separation](lean/FixedClaim.lean) from the [model definitions](lean/FixedModel.lean). The target is [Gast and Narasimha, Theorem 1, (11)](https://raw.githubusercontent.com/mlresearch/v291/64bdf945f6cfa99074510575798ee2b985706172/assets/gast25a/gast25a.pdf#page=7). The [independent specification](review/spec-review.md) preceded the reviewer's access to the proposed model. The [statement review](review/statement-review.md) compares the definitions and the elaborated proposition with the paper. The statement modules were exported separately before building the proof.

1. [Mixing](lean/FixedMixing.lean) checks the minimum over prescribed words. [Fluid optimization](lean/FixedFluid.lean) checks the stationary certificate, the positive-horizon first action and rounding. The count condition contains all allowed outputs of Algorithm 2. It forces the unique integral first assignment here. The proof also exhibits an admissible first action.
2. [Safe control](lean/FixedSafe.lean) exhibits the stationary policy with exact expected reward $7/8$ per arm at every positive time average from the specified start.
3. [Independent draws](lean/FixedCoins.lean), [one-step loss](lean/FixedLoss.lean) and [gain bounds](lean/FixedGains.lean) use randomized, time-dependent Markov schedules with a hard activation cap. For every positive even population the first LP step with zero terminal price forces a long-run upper bound of $3/4$ from that start. A controller may choose any feasible continuation in this class.
4. From every start at $N=6m^2$ with $m\ge30000$, the unconditional bound is $35/36$, strictly less than the promised $1-1/64-304/m$. This rules out (11) at every horizon and for any price. At these sizes the fractional budget term is zero and the square root in (11) is $1/m$.

Lean bounds total expected reward by the stated rate times $NT$ plus a constant independent of $T$. It also bounds any existing gain. The upper-limit deduction by division and the extension to history-dependent controls are on paper. No general convergence assertion is needed. Theorem 5 and Propositions 6 and 7 have paper proofs only.

## Clean build and kernel replay

Use Linux with Bash, Git, Python 3.10 or later, sha256sum, elan and network access. The [Ubuntu workflow](../../.github/workflows/rmab-homogeneous.yml) verifies the stable release archive by SHA-256. From a clean checkout at the repository root choose an unused output directory and run the [driver](lean/verify.sh).

~~~sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/rmab-homogeneous/lean/verify.sh "$out"
~~~

Expect “PASS FixedArm.resolution : FixedArm.Separation, Lean, Nanoda and Lean4Lean.” The [environment](../../shared/lean/release-4.37.1/environment.sh) installs the pinned tools. The driver treats Lean warnings as errors, exports the specification, builds the proof, checks its exact type and reachable axioms with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs leanchecker --from-export, nanoda_bin with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and lean4lean --import.

Compare both records. The following commands should exit silently with status zero.

~~~sh
cmp topics/rmab-homogeneous/statement.txt "$out/statement.log"
cmp topics/rmab-homogeneous/export.json "$out/summary.json"
~~~

## Pins and audit

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC the latest stable Lean release was 4.37.1. A macOS arm64 build using the pinned dependencies and a sparse mathlib cache compiled all nine modules. A second build in an empty output directory reproduced both uncompressed exports byte for byte. The Lean axiom report lists only propext, Classical.choice and Quot.sound.

The [statement](statement.txt) matched the first 29,858,819 bytes of the proof export. The [audit](export.json) found the same three axioms and 8,642 reachable declarations out of 8,642. Lean's kernel accepted the export. Nanoda checked 8,642 declarations without errors. Lean4Lean reported 7,896 checked declarations. These counts follow each tool's own reporting convention.

## Independent checks

The [blind reviewer](blind-review.md) read the anonymized paper independently of the Lean files, then compared the formal result and the source. A second agent wrote the separate specification and reconstructed the [transition and drift checks](review/reproduce.py). Its [finite optimum review](review/finite-review.md) supplies a separate attainment argument and [exact finite tests](review/finite.py). Both reviews are agent-assisted. The coordinator reran the scripts, checked the eight rendered PDF pages and verified the manuscript links. See the [commands and expected outputs](README.md#reproduction).

## Hosted rebuild

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/52427912713) at [commit 4a4075bf](https://github.com/ProgramComputer/open-math-research/commit/4a4075bf3665dff9bb2af36ec8e69caa37164ae8) reproduced the exported statement and proof records, the axiom list and all three kernel verdicts on Linux. The same workflow and all nine Lean sources are unchanged in the publication package.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25735596](https://doi.org/10.5281/zenodo.25735596) archives the nine Lean sources at [publication commit b4f50dde](https://github.com/ProgramComputer/open-math-research/commit/b4f50dded6ca85caf4043b9040704d251dac317e). The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52427912713) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52428238841) reproduced the hashes, axiom report and acceptance by all three kernels. The published ZIP was downloaded and compared with that commit. See the [archive review](archive-review.md) for checksums, contents and metadata.

# Verification of the last-iterate guarantee

**🟩 Full · Lean 4.37.1.** Both forms of [Conjecture A.3, equation (26)](https://arxiv.org/pdf/2205.15033v1#page=18) were checked on 24 December 2026. The formal claim covers the inequality for the specified recurrence. The matching example and rate calculation appear in [the paper](paper.pdf#page=4).

## Statement comparison

A separate agent specified [`Growth.Claim`](lean/Question.lean) directly from the source. This file has SHA-256 `98f53c9de305c75febef032744ff60e0cf20f00a70c26dc77ec94e040746a19b`. [`Growth.lastIterate`](lean/Solution.lean) bounds the error for every minimizer. [Weights](lean/Weights.lean) proves the scalar identities, [Potential](lean/Potential.lean) propagates convexity and controls the final value, and [Transfer](lean/Transfer.lean) handles the scale and offset.

The [blind reviewer](blind-review.md) also wrote an independent check using the infimum of the norms of the displacements to all minimizers. We separated its statement [`Growth.DistanceClaim`](lean/DistanceQuestion.lean) from [`Growth.equation26`](lean/DistanceProof.lean) and replayed this version too. The distance is used in both the growth hypothesis and the result. The given minimizer witnesses nonemptiness. The proof compares each norm with the infimum and then takes a greatest lower bound after a square root. It needs no hypothesis of uniqueness or attainment of the nearest distance.

Both formulations quantify over real inner product spaces, including the original Euclidean spaces. They impose convexity by the two-point inequality and membership in the subdifferential by the global supporting inequality. The function is real-valued. No closedness assumption is needed in the proof. Only indices strictly below the given horizon must satisfy the oracle and step hypotheses. This includes zero steps and requires no terminal subgradient. The displayed upper inequality and [the thesis, (6.26)](https://theses.hal.science/tel-04746799v1/document#page=155) determine the direction.

## Clean build and kernel replay

Use a clean checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access for the dependencies. The [Ubuntu workflow](../../.github/workflows/qg-last-iterate.yml) also pins the distribution checksum. Run each step from the repository root in the same shell.

1. Install the release. The [build environment](../../shared/lean/release-4.37.1/environment.sh) selects it, checks its revision, checks out mathlib and verifies dependency revisions against its lockfile.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

2. Build into a new directory. The optional cache fetch uses the locked mathlib dependencies. The script checks the imports with Lake and treats project warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/qg-last-iterate/lean/verify.sh "$out"
```

Expect `PASS Growth.lastIterate` and `PASS Growth.equation26`. [The driver](lean/verify.sh) uses `leanexport` to export both standalone specifications before any proof module. Each specification must be an exact byte prefix of its theorem export. [The auditor](../../shared/lean/release-4.37.1/check.py) checks that the type is the specified proposition itself, that its definition occurs in the export and that the whole export is reachable. The driver checks the axiom lists and runs `leanchecker --from-export`, `nanoda_bin` with the [restricted configuration](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import` on each proof.

3. Compare the SHA-256 records and declaration counts. Expect four silent comparisons with exit status zero.

```sh
t=topics/qg-last-iterate
cmp "$t/export.json" "$out/summary.json"
cmp "$t/statement.txt" "$out/statement.log"
cmp "$t/distance.json" "$out/distance-summary.json"
cmp "$t/distance-statement.txt" "$out/distance-statement.log"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

Local macOS arm64 runs built the project modules with the stable release and cached imports. Each theorem reported exactly `[propext, Classical.choice, Quot.sound]`. Both complete exports passed the default kernel, the independent Rust kernel Nanoda and Lean4Lean. The last column records Lean4Lean’s own count. The Linux job requires matching export digests from the pinned checkout.

| Export and audit | Statement bytes matched | Reachable declarations and Nanoda count | Lean4Lean count |
|---|---:|---:|---:|
| [Comparator](export.json) | [53,975,889](statement.txt) | 14,832 | 13,717 |
| [Distance](distance.json) | [53,976,032](distance-statement.txt) | 14,844 | 13,729 |

## Review record

The [blind review](blind-review.md) and [independent manuscript review](reader-review.md) used fresh agent contexts. Both checked the anonymized argument against the original paper and found no gap. The second reader checked the HAL thesis PDF, which the first could not access. The revision previews the terminal inequalities before introducing the weights, gives a rising-value example, derives the rate and distinguishes the symmetric Huber formula from the starting-point calculation. It also supplies the full thesis citation. The four-page PDF was inspected after the clean build. The [search record](literature.md) describes the limits of the priority check.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25606484](https://doi.org/10.5281/zenodo.25606484) contains all seven checked Lean files from [commit e722841](https://github.com/ProgramComputer/open-math-research/commit/e7228413c71b776b061773cff8a0864ac28238b0). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51616766086) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51617283004) both reproduced the two statement and proof hashes, axiom lists and three kernel verdicts for each export.

The public ZIP has SHA-256 `0e10b0f8e44508167eb2a5590b2f32f7d0bcdc993a2dcdd434643790ef9d85c9`. The [independent archive review](archive-review.md) matched all seven source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare or copy its seven `.lean` files to `topics/qg-last-iterate/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

# Verification of the restless bandit horizon counterexample

## Statement and scope

[Bandit.resolution](lean/BResolution.lean) proves [Bandit.Counterexample](lean/BClaim.lean). We exported the statement separately before building the proof of this version. The [independent statement review](review/statement.md) compared the definitions and the elaborated proposition with the source without reading the proof. It checked the real division by two in the horizon term.

1. [BQuestion](lean/BQuestion.lean) defines the three-state arm, overlap over fixed words, stationary occupation measures and their relaxation, joint conditional product expectation, randomized schedules, expected totals and convergence of normalized gains. The hard budget holds for every action in the support. Joint actions may be correlated.
2. [BArm](lean/BArm.lean) proves exact two-step overlap, passive positivity and stationary value one. Attainment with a matching upper bound even after deleting balance and budget certifies zero prices.
3. [BJoint](lean/BJoint.lean) proves the recovery bound and the probability of drawing no $A$ label. [BDrift](lean/BDrift.lean) bounds the reward plus the expected change in potential for each feasible action. [BGain](lean/BGain.lean) averages over actions, iterates the bound and checks the consequence for any limiting gain.
4. For $N=2M^2$, use $c=\sqrt{\pi/2}$ in the theorem for arbitrary nonnegative $c$. The penalty in [(15)](https://arxiv.org/pdf/2511.08097v2#page=13) is $21\tau c/(2M)$. In [(21)](https://arxiv.org/pdf/2511.08097v2#page=18) it is $160\cdot21c/M$. Both strict violations hold on the same instance. The proof covers every feasible time-indexed randomized state rule, so no solver-specific choice is needed.

This checks the disproof of the uniform horizon and the repeated segmented bound. For each schedule and start the theorem includes a bound on expected total reward of $9NT/16$ plus a constant independent of $T$. Taking the upper limit after division is a paper deduction. The theorem does not assert convergence for arbitrary schedules. The asymptotically sharp bound in Corollary 6, distinct rewards and history-dependent policies have paper proofs only.

## Clean build and kernel replay

Use a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../.github/workflows/rmab-horizon.yml) also checks the stable release download against a pinned digest.

1. Start at the repository root. Choose a new output path and run the [verification driver](lean/verify.sh). It uses the [shared release environment](../../shared/lean/release-4.37.1/environment.sh) and treats warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/rmab-horizon/lean/verify.sh "$out"
```

Expect `PASS Bandit.resolution : Bandit.Counterexample, Lean, Nanoda and Lean4Lean.` The driver compiles the separate specification and exports the statement before compiling the remaining five modules. It compares the exact prefix, checks the type, axioms and reachable declarations with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

```sh
cmp topics/rmab-horizon/statement.txt "$out/statement.log"
cmp topics/rmab-horizon/export.json "$out/summary.json"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 28 December 2026 the latest stable Lean release was 4.37.1. A fresh macOS arm64 build with warnings treated as errors used a sparse dependency cache. One local tree retained Git metadata at the specified mathlib revision and the other did not. The Linux workflow checks the pinned revisions and compares both exported records.

The [statement](statement.txt) matched the first 29,794,517 bytes of the proof export. The [closure audit](export.json) found 8,375 declarations, all reachable. The only axioms were propext, Classical.choice and Quot.sound, matching the Lean axiom report. Lean accepted the export, Nanoda checked 8,375 declarations without errors and Lean4Lean reported 7,644 checked declarations. These counts are the respective tools' reports.

A second build compiled all seven modules in an empty output directory. The uncompressed statement and proof exports matched the replayed exports byte for byte.

## Independent review

The [blind mathematical and readability review](blind-review.md) checked the anonymous paper first and then the formal scope. The [independent reconstruction](review/reconstruction.md) verified the dynamics and gave a second bound by conditioning on the next live set. Both reviews and the separate statement review were agent-assisted. The [rational checks](review/reproduce.py) are independent finite tests. The original five-page PDF was rebuilt with Tectonic and each page inspected after rendering with Poppler.

## Attribution correction, 29 December 2026 UTC

[EDGE-Public, manuscript dated 25 November 2026](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md), overview §5 and Part III, Theorems 4.1 and 6.2, already disproved the uniform horizon in (15). The [independent agent-assisted review](review/external-review.md) checked that proof and derived the failure of (21) from its bound for every policy. The [corrected literature record](literature.md#earlier-disproof) distinguishes the two examples.

The Lean theorem and the archived sources below concern ProgramComputer's three-state example with a half budget and a zero multiplier. The correction changes attribution in the documentation and manuscript. It leaves the theorem, proof files, verification results and version-specific DOI unchanged. The earlier EDGE-Public proof has a mathematical review only.

The revised five-page manuscript passed a clean Tectonic 0.17.0 rebuild with the [manuscript checker](../../shared/manuscripts/check.py). The rebuilt PDF matched the revised copy byte for byte. All five citation and verification links returned HTTP 200. An agent inspected every page after rendering with Poppler.

The [pinned research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52409847299) reproduced both export records on Linux at [research commit ce9bb25330b1727ac9da97401d90991407043f53](https://github.com/ProgramComputer/open-math-research/commit/ce9bb25330b1727ac9da97401d90991407043f53). The seven Lean modules and the checker workflow are unchanged in the publication package.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25733458](https://doi.org/10.5281/zenodo.25733458) contains all 7 checked Lean files from [commit 1506e9f](https://github.com/ProgramComputer/open-math-research/commit/1506e9f2719263a8a0f5e48a454f8ae9e50c057c). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/52409847299) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/52410209125) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `c7acffe9d5cb1786c36da3d3704ac69fe3a5afbada7248da989f91511b3d425a`. The [independent archive review](archive-review.md) matched all 7 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 7 Lean files with the seven sources in `topics/rmab-horizon/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

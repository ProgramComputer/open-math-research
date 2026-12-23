# Verification of the ADMM dual objective bound

**Full Lean 4 verification** of the first inequality after Example 3, [Section 3, printed p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19) in [Zamani, Abbaszadehpeivasti and de Klerk (2024)](https://doi.org/10.1007/s10107-023-02037-0). Checked 23 December 2026.

## What the theorem checks

A separate agent working from the paper specified [`Admm.DualClaim`](lean/AdmmDualQuestion.lean) and [`Admm.DualInfimumClaim`](lean/AdmmDualValue.lean) independently of the proposed proof. The theorem [`Admm.dual_resolution`](lean/AdmmDualResolution.lean) has the latter type. The statement module SHA-256 is `38e6efb3cd75b2cd13dbfdcefea31c17244b9637acd0a35a4027b0a24ad481d6`.

- [`Relative`](../admm-residual/lean/AdmmQuestion.lean) is Definition 1 in segment form. Expanding the quadratic in a convex combination gives its squared difference term. Each objective is represented by its effective domain and values there. The initial second block can lie outside that domain.
- The statement uses the two minima over all competitors in Algorithm 1 and the exact unscaled multiplier update. Strong duality at a feasible optimum and an optimal multiplier gives the saddle inequality. This proof works for real inner product spaces. The paper's Euclidean setting and nonzero maps are included.
- The published assumptions give $N\ge4$, $0\lt t\le c_1$ and both relative moduli positive. The authors' Theorem 3 covers zero second curvature. [Version history and prior work](literature.md) explain the earlier choice of horizon.
- `dualGap_iff` proves the equivalence of the comparison over every domain pair with boundedness below of the final Lagrangian values and the difference of the two real infima. Both sets contain the value at the feasible pair. No minimizer for the final unaugmented Lagrangian is needed.
- The [scalar equality case](paper.pdf#page=5) is a supplementary written proof. The conjectured upper bound is the full formal claim.

## Dependencies and argument

The driver uses eight modules from [the companion proof](../admm-residual/lean) for the definition, supporting inequalities, normalized data, weighted summation, mean and curvature bounds. [`AdmmDualBridge`](lean/AdmmDualBridge.lean) derives the dual comparison from the two minimizations. [`AdmmDualEstimate`](lean/AdmmDualEstimate.lean) retains the terminal function values. [`AdmmDualClose`](lean/AdmmDualClose.lean) reserves twice the lag weight used for feasibility. [`AdmmDualFinish`](lean/AdmmDualFinish.lean) shifts the multiplier and completes the final two squares. The two proof statements share interpolation lemmas. The primal feasibility conclusion is unnecessary here.

An [independent agent](independent.md) reconstructed the weighted identities and compared the source, hypotheses and conclusion. A [fresh blind reviewer](blind.md) received an anonymized manuscript and the fifteen Lean modules. The [editorial response](manuscript-review.md) records the final changes.

## Build and replay

Use a checkout of this repository, Bash, Git, Python 3.10 or later, `sha256sum` and a complete Lean 4.37.1 distribution on the path. With elan, run the following from the repository root. The output directory must be new.

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/admm-dual/lean/verify.sh /tmp/admm-dual-check
~~~

The [driver](lean/verify.sh) copies the sources and uses the [shared environment](../../shared/lean/release-4.37.1/environment.sh). It checks the compiler revision, mathlib and its manifest dependencies, builds the imports, and compiles the proof with warnings as errors. `MATHLIB_SRC` can point to a matching checkout. The [Linux workflow](../../.github/workflows/admm-dual.yml) sets `USE_MATHLIB_CACHE=1` to obtain compiled imports. The first local run paused when Lake began regenerating compressed build artifacts. A run with the pinned compiled imports passed. After restoring the generated files, the complete driver also passed with Lake on macOS. All fifteen proof modules compiled from source into a new directory each time.

| Component | Pin |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1), stable at publication | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and manifest](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| `leanexport` and `leanchecker` | Lean release binaries, export 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The standalone statement is exported before the solution modules are compiled. Its full 51,115,796 bytes are the initial bytes of the proof export. See the [statement digest](statement-linux.txt). The [closure checker](../../shared/lean/release-4.37.1/check.py) verifies the exact theorem type and includes the definition of the independently specified claim in the proof dependencies.

## Results

- The axiom reports for `Admm.dual_estimate`, `Admm.dual_comparison` and `Admm.dual_resolution` contain only `propext`, `Classical.choice` and `Quot.sound`. The [export audit](audit-linux.json) reports those same three axioms across 14,934 reachable declarations. There are no placeholders or custom axioms.
- The full proof export has SHA-256 `0997d9b5c4a8f3866699fb3b24b6f11917084e6d3b696493794edffa12cd5ba8`. The official `leanchecker --from-export` accepted it. The Rust kernel `nanoda_bin` using the [restricted configuration](../../shared/lean/release-4.37.1/nanoda.json) checked 14,934 declarations with no errors. `lean4lean --import` reported 13,805 checked on the same export. Counts follow the checkers' respective conventions.

Expect `PASS: Admm.dual_resolution : Admm.DualInfimumClaim, Lean, Nanoda and Lean4Lean.` Compare the records with the commands below. Both should exit successfully with no output.

~~~sh
cmp topics/admm-dual/audit-linux.json /tmp/admm-dual-check/summary.json
cmp topics/admm-dual/statement-linux.txt /tmp/admm-dual-check/statement.log
~~~

## Reproducibility across systems

[Research PR #625](https://github.com/ProgramComputer/open-math-research/pull/625) rebuilt the proof on [Ubuntu 24.04](https://github.com/ProgramComputer/open-math-research/actions/runs/51365702626). The complete 70,126,836-byte export matched the macOS proof byte for byte. The statement digest, type and axiom reports and all three replay logs also matched. While the artifact is retained, run

~~~sh
gh run download 51365702626 --repo ProgramComputer/open-math-research -n admm-dual-audit -D /tmp/admm-dual-linux
cmp /tmp/admm-dual-check/solution.ndjson /tmp/admm-dual-linux/solution.ndjson
~~~

The comparison should exit successfully with no output.

The [publication run on Linux](https://github.com/ProgramComputer/open-math-research/actions/runs/51366328474) for [PR #626](https://github.com/ProgramComputer/open-math-research/pull/626) reproduced the same complete export and logs.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25571999](https://doi.org/10.5281/zenodo.25571999) archives the fifteen Lean sources at [verified commit a64ad8f2](https://github.com/ProgramComputer/open-math-research/commit/a64ad8f279959ae113a52a76d09b7922e76930b7). The ZIP includes the eight modules imported from the companion topic. A separate agent compared the public archive with the import closure and source bytes at that commit. We rebuilt the public ZIP in an empty directory using the pinned driver. The statement and full proof exports matched byte for byte, and all three checkers passed.

To repeat the archive check, use the prerequisites above, `curl`, `unzip` and a Git checkout containing the verified commit. Start from the repository root. The archive supplies every Lean source. Git supplies the build and audit scripts and the expected results.

~~~sh
set -eo pipefail
stage=$(mktemp -d)
rev=a64ad8f279959ae113a52a76d09b7922e76930b7
src=topics/admm-dual
git archive "$rev" shared/lean/release-4.37.1 shared/lean/publication/audit_export.py \
    "$src/lean/verify.sh" "$src/audit-linux.json" "$src/statement-linux.txt" | tar -x -C "$stage"
cd "$stage"
curl -fsSL https://zenodo.org/api/records/25571999/files/admm-dual-Lean.zip/content -o proof.zip
echo '38617533070a311c073b2a2be13366c963e8d925ed58b552e81fa74dff53ff22  proof.zip' | sha256sum -c -
unzip -q proof.zip -d "$src/lean"
bash "$src/lean/verify.sh" "$stage/out"
cmp "$src/audit-linux.json" out/summary.json
cmp "$src/statement-linux.txt" out/statement.log
pwd -P
~~~

Expect `proof.zip: OK` and the driver's `PASS` line. Both comparisons should succeed silently. The final line prints the temporary build directory.

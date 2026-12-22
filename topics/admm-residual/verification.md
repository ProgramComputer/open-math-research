# Verification of the ADMM primal residual theorem

**Full Lean 4 verification of the primal residual inequality in [Zamani, Abbaszadehpeivasti and de Klerk, section 3, p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19).** Checked 22 December 2026.

## Specification and scope

A separate agent wrote [AdmmQuestion.lean](lean/AdmmQuestion.lean) from the original question, independently of the proof modules. Its SHA-256 is `0b4cef5293cf0450723a6e58e55464d7d69cbc6544e67f75e62e43198246e5b3`. [Admm.resolution](lean/AdmmResolution.lean) proves `Admm.Claim` in that file.

- `Relative` is Definition 1 in segment form. Expanding the squared norm at a convex combination after subtracting the curvature quadratic gives exactly the correction in `Relative`. The domain sets record where the extended functions are finite. Values elsewhere are immaterial.
- A feasible optimizer and a dual optimizer with zero gap give the comparison with every pair in the Lagrangian at the multiplier. The comparison holds because the feasible pair attains the infimum there. This is the saddle condition in `Claim`.
- Algorithm 1 is represented by both block minimizations against every competitor on its effective domain and the unscaled multiplier update. The initialization is unrestricted. The first minimization uses the previous second block. Constants independent of the variable being minimized are omitted. No inverse or full rank is needed.
- The stated result holds for any real inner product spaces and linear maps with the assumed minima. This includes the original closed proper objectives on Euclidean spaces. The parameters are exactly the positive two-curvature regime with $0\lt t\le c_1$ and $N\ge4$. The case $c_2=0$ is the authors' Theorem 4. The [earlier version](literature.md) with a different horizon, the dual objective conjecture and the supplemental scalar equality construction are outside this Lean claim.

## Argument and reviews

1. [Support](lean/AdmmSupport.lean) and [normalization](lean/AdmmBridge.lean) derive the [interpolation data](lean/AdmmData.lean) from the block comparisons and saddle condition.
2. [Potential](lean/AdmmPotential.lean), [deviation estimate](lean/AdmmVariance.lean) and [summation](lean/AdmmChain.lean) retain the weighted variation needed at the last step.
3. [Rescaling](lean/AdmmScale.lean), [two curvature estimates](lean/AdmmTail.lean), [remaining square](lean/AdmmClose.lean) and [combination](lean/AdmmFinish.lean) recover the squared denominator.
4. [Admm.estimate and Admm.resolution](lean/AdmmResolution.lean) prove the normalized estimate and then the original inequality.

An [independent reconstruction](independent.md) checked the primary source against the twelve anonymous modules. A separate [blind review](blind.md) examined the primary source, anonymous argument and modules without authorship or earlier verdicts. Both were fresh agent-assisted reviews. Formatting for GitHub was adjusted separately. The Lean files supplied to both reviewers are exactly the files used for replay.

## Build and replay

Start at the repository root with an unused destination, Bash, Git, Python 3.10 or newer, `sha256sum` and a complete stable Lean distribution. With elan installed, run

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/admm-residual/lean/verify.sh /tmp/admm-check
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.1/environment.sh) to check the compiler revision, clone the pinned mathlib tag and build the imported modules. It checks dependency revisions and tracked source cleanliness against the manifest. `MATHLIB_SRC` may point to a matching checkout. The [Linux workflow](../../.github/workflows/admm-residual.yml) sets `USE_MATHLIB_CACHE=1` to fetch available compiled imports before the build. The script defaults to a source build on a fresh checkout.

| Component | Exact revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib v4.37.1 and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Exporter and official checker | Lean release binaries, `lean4export` format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled revisions](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt) |

The driver compiles `AdmmQuestion` first and exports `Admm.Claim` before compiling any proof module. It then exports `Admm.resolution` and requires the entire statement export to be a byte-for-byte prefix. The [closure audit](../../shared/lean/release-4.37.1/check.py) requires the theorem type to be the standalone constant itself, including its definition in the dependency graph. The exact exports are replayed with `leanchecker --from-export`, the independent Rust kernel `nanoda_bin` with [restricted axioms](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import`.

## Outcomes

The clean macOS build used the pinned checkout with warnings as errors. All twelve modules compiled. Both `#print axioms Admm.estimate` and `#print axioms Admm.resolution` returned exactly `propext`, `Classical.choice` and `Quot.sound`. No placeholder or custom axiom is used.

- The [standalone statement digest](statement-linux.txt) covers 54,167,482 bytes. They matched the entire prefix of that length of the proof export. SHA-256 `8dae5c422ef34ed72b3daace351f9a5e336e0d07e409d428d2ed31342694da90`.
- The [closure report](audit-linux.json) found `Admm.resolution : Admm.Claim`, 14,929 reachable declarations and the same three axioms. The export SHA-256 is `713e27367689f5242c2ab7417963100b18c91ab9d4ede3c88591701b361e416d`.
- The Lean kernel accepted the exported solution. Nanoda reported 14,929 declarations with no errors and Lean4Lean reported 13,800 checked. These counts are the respective tools' own output on the same file.

Compare the audit and standalone statement digest with the recorded ones using

~~~sh
cmp topics/admm-residual/audit-linux.json /tmp/admm-check/summary.json
cmp topics/admm-residual/statement-linux.txt /tmp/admm-check/statement.log
~~~

For a source archive use the exact verified commit for the shared configuration and verification driver. Extract the twelve `Admm*.lean` files into `topics/admm-residual/lean/` and run the same build in a fresh destination.

## Independent builds

The Linux jobs for [research PR #592](https://github.com/ProgramComputer/open-math-research/actions/runs/51093784629) and [publication PR #593](https://github.com/ProgramComputer/open-math-research/actions/runs/51093921133) rebuilt the proof and ran all three checkers. Both full proof exports matched the macOS export byte for byte. The standalone statement digest and byte count, axiom reports, export audits and all three kernel logs agreed. The runs used the same pinned versions and the Linux workflow's mathlib cache option. The following command retrieves one run while GitHub retains its artifacts.

~~~sh
gh run download 51093921133 --repo ProgramComputer/open-math-research -n admm-residual-audit -D /tmp/admm-linux
cmp /tmp/admm-check/solution.ndjson /tmp/admm-linux/solution.ndjson
~~~

## Proof archive

[Zenodo DOI 10.5281/zenodo.25532815](https://doi.org/10.5281/zenodo.25532815) archives the twelve Lean proof files from [verified commit 4f5a136](https://github.com/ProgramComputer/open-math-research/commit/4f5a1364d674a89c388d3ea3f58007747ad0188f). The downloaded ZIP matched the checked archive byte for byte, with SHA-256 `1418939341dc62d2e4b1a6f73ff9eef316841bddd013f9f79c264bb14826491e`. The extracted sources passed a fresh build and replay. A second build using the commands below also reproduced the complete statement and proof exports byte for byte. An independent agent compared the public files with the import closure and repository sources at that commit.

To reproduce the download and build without overwriting a checkout, start in the repository root. This uses Git only for the pinned drivers and expected hashes. Every topic module comes from the public archive.

~~~sh
set -eo pipefail
stage=$(mktemp -d)
rev=4f5a1364d674a89c388d3ea3f58007747ad0188f
src=topics/admm-residual
git archive "$rev" shared/lean/release-4.37.1 shared/lean/publication/audit_export.py \
    "$src/lean/verify.sh" "$src/audit-linux.json" "$src/statement-linux.txt" | tar -x -C "$stage"
cd "$stage"
curl -fsSL https://zenodo.org/api/records/25532815/files/admm-residual-Lean.zip/content -o proof.zip
echo '1418939341dc62d2e4b1a6f73ff9eef316841bddd013f9f79c264bb14826491e  proof.zip' | sha256sum -c -
unzip -q proof.zip -d "$src/lean"
bash "$src/lean/verify.sh" "$stage/out"
cmp "$src/audit-linux.json" out/summary.json
cmp "$src/statement-linux.txt" out/statement.log
~~~

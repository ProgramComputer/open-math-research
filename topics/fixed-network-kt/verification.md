# Verification record for scalar fixed-network KT

**🟩 Full · Lean 4.37.0.** The [proof](lean/ScalarResolution.lean) establishes the [separately defined question](lean/ScalarQuestion.lean) in [#542](https://github.com/ProgramComputer/open-math-research/issues/542). See the [source comparison](literature.md), [independent reconstruction](independent.md) and [fresh blind report](blind.md). Both reviews are agent-assisted. The theorem concerns the scalar specialization with the network fixed before the budget.

## Coverage

1. [Matrix and means](lean/ScalarMatrix.lean), [complex spectral condition](lean/ScalarRadius.lean) and [gamma potential](lean/ScalarKT.lean) are part of the specification. The [spectral argument](lean/ScalarSpectral.lean) supplies a positive integer power for every permitted matrix, with no symmetry premise. The budget precedes the endowment, comparator and stream.
2. The [update and loss](lean/ScalarQuestion.lean) use the negative subgradient at the actual local prediction, before mixing. The [averaging](lean/ScalarMix.lean) and [cost](lean/ScalarLoss.lean) lemmas cover all legal choices of feedback and both ordered averages. The individual feedback bound follows from global Lipschitz continuity.
3. The [endpoint rules](lean/ScalarRules.lean), [transport](lean/ScalarConvex.lean), [gamma quotient](lean/ScalarRatio.lean), [midpoint estimate](lean/ScalarMid.lean), [chord variation](lean/ScalarSlack.lean) and [local perturbation bound](lean/ScalarStep.lean) control exponentially sensitive predictions. The proof of `tracking` allows a factor two in the initial mixing estimate. The [finite regret bound](lean/ScalarResolution.lean) keeps a nonnegative reserve on the left. The [terminal estimate](lean/ScalarGrowth.lean) is uniform over the entire reachable interval.
4. For each fixed endowment and comparator and each $\delta\gt0$, one threshold works for all streams at all larger horizons. This is the uniform upper-bound formulation of worst-case sublinear regret. Zero losses give zero regret and the finite estimate bounds all streams from above. Every legal finite history extends by zero losses and feedback. No two-sided asymptotic assertion about individual streams is needed. The separate rational example in [check.py](check.py) illustrates the sufficient criterion and lies outside the formal claim.

## Build and replay

Use Bash, Git, Python 3.10 or newer, `sha256sum` and a full stable Lean distribution. Start at the repository root with an unused output directory.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/fixed-network-kt/lean/verify.sh /tmp/gossip-check
cmp topics/fixed-network-kt/audit.json /tmp/gossip-check/summary.json
python3 -I topics/fixed-network-kt/check.py
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.0/environment.sh) to build the required mathlib modules with the pinned compiler and check the exact revisions of its dependencies. Set `MATHLIB_SRC` to reuse a clean checkout at that revision. The [Linux workflow](../../.github/workflows/fixed-network-kt.yml) starts without such a checkout.

| Tool | Pin |
|---|---|
| [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) | `0c200c9b54fe785fbaeea52be8f47c60245788bc` at tag `v4.37.0-rc2`, [lockfile](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json), rebuilt with stable Lean |
| Exporter and default checker | Bundled with Lean 4.37.0, export format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled checker revisions](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt) |

The driver compiles the statement before the solution and runs the following commands in the build directory with its environment set.

~~~sh
leanexport ScalarResolution -- Gossip.resolution > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Gossip.resolution Gossip.FixedNetworkQuestion
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

## Outcomes

On 15 December 2026 the clean macOS arm64 build compiled all 15 Lean modules with warnings treated as errors. The [audit](audit.json) found 52,510 declarations, all reachable. The [checker](../../shared/lean/release-4.37.0/check.py) required the exact named type and the corresponding definition in the closure. Export SHA-256 was `572f667645028b9632ee7d54ffe0b9b35b06325e6dc862d2a9b87156e8e7071d`. The axiom report was

~~~text
'Gossip.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's default kernel accepted the export. The independent Rust checker Nanoda reported 52,510 declarations with no errors, matching the audited closure. Lean4Lean also accepted the export and reported its own count of 50,477 checked declarations. The source and export audits found no proof placeholder or unproved custom axiom.

## Independent statement comparison

The first comparison started before the proof export existed. Retrying after completion matched byte for byte, as did the independent comparison. An isolated build used just the four modules needed for the statement. Its export was an exact prefix of the solution export through line 3,337,044, including the definition of the proposition. To repeat after the build above, use a fresh Bash shell at the repository root, with `MATHLIB_SRC` set to the same checkout used above.

~~~sh
set -euo pipefail
export MATHLIB_SRC=/tmp/gossip-check/mathlib
stage=/tmp/gossip-statement
mkdir "$stage"
mods="ScalarMatrix ScalarRadius ScalarKT ScalarQuestion"
for m in $mods
do
  cp "topics/fixed-network-kt/lean/$m.lean" "$stage/"
done
source shared/lean/release-4.37.0/environment.sh "$stage"
cd "$stage"
for m in $mods
do
  "$tools/lean" -DwarningAsError=true -s 64000 -o "$m.olean" "$m.lean"
done
"$tools/leanexport" ScalarQuestion -- Gossip.FixedNetworkQuestion > statement.ndjson
python3 -I - <<'PY'
import hashlib
from pathlib import Path
s = Path("statement.ndjson").read_bytes()
assert len(s) == 180110848
assert hashlib.sha256(s).hexdigest() == "1b250c4a95524ecc374f91c03b7b38d606657e8400cf44de89b465ce14c9bb12"
with open("/tmp/gossip-check/solution.ndjson", "rb") as proof:
    assert proof.read(len(s)) == s
PY
~~~

## Hosted runs

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49530982645) on [research PR #559](https://github.com/ProgramComputer/open-math-research/pull/559) and the [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49531434888) on [publication PR #560](https://github.com/ProgramComputer/open-math-research/pull/560) each built the proof with stable Lean 4.37.0 and replayed the export with the three checkers. The downloaded audit files matched the local and ZIP rebuild summaries byte for byte. Lean 4.37.0 was the latest stable release at publication.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25237508](https://doi.org/10.5281/zenodo.25237508) archives the Lean sources at [verified commit ed339a7](https://github.com/ProgramComputer/open-math-research/commit/ed339a744f73395a279b5bd673a7cbb434ad097f). The ZIP downloaded from the public record matched the rebuilt archive byte for byte. An independent agent checked the public files against the import closure and repository sources at that commit.

The proof-only source package consists of the 15 Lean files in [lean](lean/). All other dependencies are from the pinned Lean and mathlib distributions. The shared build driver and review records stay in this repository.

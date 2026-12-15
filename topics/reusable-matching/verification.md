# Verification record for sample-free weighted reusable matching

**🟩 Full · Lean 4.37.0.** [`Reuse.resolution`](lean/RmResolution.lean) proves the separately specified [`Reuse.SampleFree`](lean/RmQuestion.lean). The target is the final question in [Bei, Tang and Wu, v1, §6, p. 23](https://arxiv.org/pdf/2610.01993v1#page=23) in their [§2 model](https://arxiv.org/pdf/2610.01993v1#page=5). The theorem gives one finite priority distribution and one positive improvement for every instance.

## Scope of the check

* The [decision rule](lean/RmDynModel.lean) uses resources with arbitrary nonnegative real rewards, one unit each, a fixed tie order and a finite sequence of requests. It chooses the highest-priority free compatible resource. The [raw-duration model](lean/RmRaw.lean) records a duration $d$ by $d-1$ with no upper bound. [Admissibility and information invariance](lean/RmDynRaw.lean) verify that changing the laws, future menus and unobserved cells cannot distinguish two decisions with the same observed past, current menu, rewards and private ranks.
* The [benchmark](lean/RmRaw.lean) is any feasible policy satisfying causality on its own observation history. It may depend on future requests and the full distribution information. Its charge is the sum of rewards times assignment probabilities. A bound against each fixed benchmark policy covers an optimum, and averaging over independent benchmark seeds preserves the bound.
* The [projection](lean/RmProjection.lean) proves that the policy's expected reward is unchanged when durations are capped at the horizon plus one. The proof of [benchmark feasibility](lean/RmDynRaw.lean) permits observations of the original, uncapped values. The theorem also includes the full finite product experiment, with [expected reward](lean/RmDynLaw.lean) obtained by summing over tables.
* The [occupancy argument](lean/RmLP.lean) compares cumulative uses at every time. [The greedy dynamics](lean/RmDynGreedy.lean) and [profile construction](lean/RmDynProfile.lean) discharge the assumptions of the [weighted comparison](lean/RmBound.lean) for every feasible occupancy vector. The profile is an intermediate lemma. The final claim never assumes the algorithm is competitive or that a scan theorem is true.
* [Rank construction](lean/RmRanks.lean), [threshold estimates](lean/RmThreshold.lean), [accounting](lean/RmAggregate.lean), [priority changes](lean/RmSignal.lean), [conditional expectations](lean/RmConditional.lean), [intervening assignments](lean/RmCharge.lean) and [auxiliary comparison](lean/RmAuxiliary.lean) supply the quantitative gain. The type existentially quantifies the finite distribution with parameter $K$ and requires $\delta=1/(100K^2)\gt0$. The proof supplies the distribution from the manuscript through `rank_exists`. The closed numeral $K=100+2^{1{,}999{,}999}$ comes from that witness.

**Probability convention.** Independent potential draws are indexed by resource and time. The history fixes precisely the previously revealed cells for a deterministic policy. Its next selected cell, given that history, has the correct fresh law. Multiplying the probabilities of successive observations gives the identical transcript law when draws are instead indexed by the number of uses. This equivalence is explained in the [independent reconstruction](independent.md). Lean uses the cell formulation directly. Its `RawLaw` assumes event probabilities with finite additivity and independence of each cell's capped category from events determined by all other raw cells, as satisfied by the original independent product law. The theorem does not construct countable product measures or separately formalize a change of sample space. Its finite experiment constructs the product law explicitly.

The [blind referee](review.md) checked the anonymized proof, model, constants and formal coverage. Both reviews were agent-assisted. The [Python policy](policy.py) is an executable illustration for rational weights. It lies outside the Lean claim. No real-world experiment or human peer review is claimed.

## Build and replay

Use Bash, Git, Python 3.10 or newer, `sha256sum` and a full stable Lean distribution. Start at the repository root with an unused output directory.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/reusable-matching/lean/verify.sh /tmp/matching-check
cmp topics/reusable-matching/audit.json /tmp/matching-check/summary.json
python3 -I topics/reusable-matching/policy.py
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.0/environment.sh) to build the required mathlib modules with the pinned compiler and check the exact revisions of its dependencies. Set `MATHLIB_SRC` to reuse a clean checkout at that revision. The [Linux workflow](../../.github/workflows/reusable-matching.yml) starts without such a checkout.

| Tool | Pin |
|---|---|
| [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) | `0c200c9b54fe785fbaeea52be8f47c60245788bc` at tag `v4.37.0-rc2`, [lockfile](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json), rebuilt with stable Lean |
| Exporter and default checker | Bundled with Lean 4.37.0, export format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled checker revisions](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt) |

The driver compiles the statement before the solution and runs the following commands in the build directory with its environment set.

~~~sh
leanexport RmResolution -- Reuse.resolution > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Reuse.resolution Reuse.SampleFree
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

## Outcomes

On 15 December 2026 the local macOS arm64 build compiled all 28 modules with warnings treated as errors. The [audit](audit.json) contains the hash, axiom set and exported type. All 11,077 declarations are reachable. The [export checker](../../shared/lean/release-4.37.0/check.py) required the theorem's type to be exactly the named specification and found its definition in the closure. The export SHA-256 is `13a05ba73462617e18b260cbc136991869f84ad2395ef7a52e0125cab6cc2e25`. Lean reported

~~~text
'Reuse.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The export contains exactly these three standard axioms. There are no placeholders or custom axioms. The default kernel accepted the proof. Nanoda checked 11,077 declarations with no errors and Lean4Lean reported 10,217 checked declarations. These are the checkers' own counts. Rebuilding the extracted source archive gave the identical proof export and passed all three replays.

## Independent statement comparison

An isolated build used just the seven modules needed for the statement. Its export was an exact prefix of the solution export through line 694,189, including the definition of the proposition. To repeat after the build above, use a fresh Bash shell at the repository root, with `MATHLIB_SRC` set to the same checkout used above.

~~~sh
set -euo pipefail
export MATHLIB_SRC=/tmp/matching-check/mathlib
stage=/tmp/matching-statement
mkdir "$stage"
mods="RmBase RmModel RmDynModel RmRaw RmAv RmLPBase RmQuestion"
for m in $mods
do
  cp "topics/reusable-matching/lean/$m.lean" "$stage/"
done
source shared/lean/release-4.37.0/environment.sh "$stage"
cd "$stage"
for m in $mods
do
  "$tools/lean" -DwarningAsError=true -s 64000 -o "$m.olean" "$m.lean"
done
"$tools/leanexport" RmQuestion -- Reuse.SampleFree > statement.ndjson
python3 -I - <<'PY'
import hashlib
from pathlib import Path
s = Path("statement.ndjson").read_bytes()
assert len(s) == 36551466
assert hashlib.sha256(s).hexdigest() == "85d3eb8bebbbd13f58ef55051bf3f20e2d4d53ae3a61cb87c78f9842f96c1493"
with open("/tmp/matching-check/solution.ndjson", "rb") as proof:
    assert proof.read(len(s)) == s
PY
~~~

## Hosted runs

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49478539860) on [research PR #555](https://github.com/ProgramComputer/open-math-research/pull/555) and the [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49478608542) on [publication PR #556](https://github.com/ProgramComputer/open-math-research/pull/556) each built the proof with stable Lean 4.37.0 and replayed the export with the three checkers. The downloaded audit files matched the local and ZIP rebuild summaries byte for byte. Lean 4.37.0 was the latest stable release at publication. The [first publication attempt](https://github.com/ProgramComputer/open-math-research/actions/runs/49478608542/attempts/1) stopped when the toolchain download connection reset. The rerun used the same commit and pins.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25225670](https://doi.org/10.5281/zenodo.25225670) archives the Lean sources at [verified commit b621a38](https://github.com/ProgramComputer/open-math-research/commit/b621a384e575b07adbcb274d0883fa8ee7ba3ead). The ZIP downloaded from the public record matched the rebuilt archive byte for byte. An independent agent checked the public files against the import closure and repository sources at that commit.

All 28 repository proof modules imported transitively from `RmResolution`, including the root itself, are under `topics/reusable-matching/lean/`. The ZIP contains only those Lean sources with the ISC license in the ZIP comment. Its SHA-256 is `2461c77ad7b87c31e0dfe0264f2a377410a02ec7cd6325078b9d49d45f46666d`. Compare the extracted files with that directory at the checked commit and use the repository driver to rebuild.

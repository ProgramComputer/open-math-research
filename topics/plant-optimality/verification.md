# Verification of the plant optimality counterexamples

**🟩 Full · Lean 4.37.0.** The theorem [`Economic.resolution`](lean/PlantResolution.lean) proves [`Economic.Claim`](lean/PlantStatement.lean). The claim is an explicit scalar witness against the optimality conclusion (25) of [Conjecture 2](literature.md). It includes the prescribed updates and converged runs. A single failed plant equality suffices for the disproof. Here each alternative violates both.

## Scope comparison

* [Data and objectives](lean/PlantBase.lean) and the [problem statement](lean/PlantQuestion.lean) fix the dynamics, eliminate outputs by equality and keep the true constrained equilibrium minimization. The inequality is strictly inactive. The plant and model maps and actual Jacobians are part of the statement. [The observer identity](lean/PlantStatement.lean) gives exact nominal estimation after two steps.
* [Controls and adjoints](lean/PlantFormula.lean), [global minimization](lean/PlantSolve.lean) and the [uniform turnpike](lean/PlantTurnpike.lean) cover arbitrary estimates, all horizons and every associated optimal trajectory. The derivatives use the modified output in (23d) and the positive terminal cost.
* [Plant derivatives](lean/PlantJets.lean) and [cost inequalities](lean/PlantShape.lean) prove the global and local comparisons. The [common trajectory](lean/PlantRun.lean) covers the measurement, observer, global solve, first input, midpoint input and adjoint, exact gradient, filtered modifier and next plant state. The [resolution](lean/PlantResolution.lean) combines these facts with the [geometric bound](lean/PlantAttract.lean) for the two feedback coordinates of any valid perturbed trajectory. Existence from the prescribed zero initialization is explicit. There is no additional general existence claim for perturbed trajectories.
* The [fresh blind review](blind.md) and [independent reconstruction](independent.md) were agent-assisted. Both check the journal interpretation. We use the gradient sampling convention in Algorithm 2 for the neighborhood estimate. The two conventions in (18) and the algorithm agree on all three counterexample runs. The conclusion concerns the starred minimizers in (1). It leaves a narrower stationarity claim untouched.
* [Exact rational regressions](check.py) give 44 evaluations of the cost identities and 2,187 comparisons of horizon objectives. These checks are separate from the formal proof.

## Build and replay

Use Bash, Git, Python 3.10 or newer, `sha256sum` and a full stable Lean distribution. Start at the repository root with an unused output directory.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/plant-optimality/lean/verify.sh /tmp/plant-check
case "$(uname -sm)" in
  "Linux x86_64") ref=audit-linux.json ;;
  "Darwin arm64") ref=audit.json ;;
  *) echo "No pinned raw digest for this architecture" >&2; exit 1 ;;
esac
cmp "topics/plant-optimality/$ref" /tmp/plant-check/summary.json
python3 -I topics/plant-optimality/check.py
python3 -I topics/plant-optimality/replication.py /tmp/plant-check/solution.ndjson
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.0/environment.sh) to build the required mathlib modules with the pinned compiler and check the exact revisions of its dependencies. Set `MATHLIB_SRC` to reuse a clean checkout at that revision. The [Linux workflow](../../.github/workflows/plant-optimality.yml) starts without such a checkout.

| Tool | Pin |
|---|---|
| [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) | `0c200c9b54fe785fbaeea52be8f47c60245788bc` at tag `v4.37.0-rc2`, [lockfile](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json), rebuilt with stable Lean |
| Exporter and default checker | Bundled with Lean 4.37.0, export format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled checker revisions](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt) |

The driver compiles the statement before the solution and runs the following commands in the build directory with its environment set.

~~~sh
leanexport PlantResolution -- Economic.resolution > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Economic.resolution Economic.Claim
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

## Outcomes

On 16 December 2026 the clean macOS arm64 build compiled all 11 Lean modules with warnings treated as errors. The [audit](audit.json) found 28,125 declarations, all reachable. The [checker](../../shared/lean/release-4.37.0/check.py) required the exact named type and the corresponding definition in the closure. Export SHA-256 was `59366277c0e6ba95bb00c411d2b7eb813ae95364bcdbf43f552302f1bb06d9b1`. The axiom report was

~~~text
'Economic.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's default kernel accepted the export. The independent Rust checker Nanoda reported 28,125 declarations with no errors, matching the audited closure. Lean4Lean also accepted the export and reported its own count of 26,651 checked declarations. The source and export audits found no proof placeholder or unproved custom axiom.

## Cross-platform check

The first [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/49797985848) passed all three kernel replays but failed the final file comparison. The Linux export had SHA-256 `c7db967cdc8989256072773619cce084a57290e633529ed6fc8fe926efebb0c5`. The [Linux audit](audit-linux.json) differs from the [macOS audit](audit.json) only in this field. The workflow checks the Linux digest exactly and preserves the export for comparison. The same driver on both platforms now exports the statement before compiling any proof module and verifies its full byte prefix. The proof sources and the three kernel checks are unchanged.

**Pass.** The two exports of `Economic.resolution` agree up to bound-variable names. Their raw SHA-256 digests differ. An independent agent-assisted streaming comparison found only three differing lines out of 2,979,052. Each changes the last numeric component of a generated `_hygCtx._hyg` name in `Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno`.

| Export line | Name ID | macOS → Linux | Expressions referencing the name |
|---|---|---|---|
| 2685536 | 155617 | 157 → 155 | `forallE` 2503403, 2503419 and `lam` 2503448, 2507980 |
| 2685579 | 155623 | 181 → 179 | `lam` 2503440 |
| 2688720 | 155637 | 132 → 130 | `lam` 2508156 |

All six references are binder labels. They occur in the type and value of the private helper `faaDiBruno_aux2.match_1_1` and the proof of `faaDiBruno_aux2`. No other name uses them as a prefix. No declaration name, constant reference, universe parameter or de Bruijn index changes. Lean binds variables by index, so the renamings preserve the expressions up to alpha-equivalence.

The isolated export of `Economic.Claim` is the exact 74,318,449-byte prefix of both solutions through line 1,392,449. Both export `Economic.resolution : Economic.Claim` with the uninstantiated constant as its exact type (expression 2780870) and proof expression 2785824. All 28,125 declarations and 2,785,825 expressions are reachable, including the six binders. The only axioms are `Classical.choice`, `Quot.sound` and `propext`. The comparison establishes exactly what differs and leaves the underlying cause of the different suffix numbers unspecified.

Both replacement jobs passed. See the [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/49802880480) on [#564](https://github.com/ProgramComputer/open-math-research/pull/564) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/49803065043) on [#565](https://github.com/ProgramComputer/open-math-research/pull/565). Their Linux exports agreed byte for byte. The downloaded Linux export also passed Lean, Nanoda and Lean4Lean replay on macOS.

Use the [comparison script](binder-check.py) with independent builds on macOS arm64 and Linux x86-64 as above and the isolated statement below. To use a hosted build while GitHub retains the artifact, download it into an unused directory instead of building on Linux. The commands assume the macOS output at /tmp/plant-check.

~~~sh
gh run download 49802880480 --repo ProgramComputer/open-math-research -n plant-optimality-audit -D /tmp/plant-linux
python3 -I topics/plant-optimality/binder-check.py /tmp/plant-check/solution.ndjson /tmp/plant-linux/solution.ndjson /tmp/plant-statement/statement.ndjson
~~~

## Independent statement comparison

On macOS an isolated build used just the three modules needed for the statement. Its export was an exact prefix of the solution export through line 1,392,449, including the definition of the proposition. To repeat this macOS comparison after the build above, use a fresh Bash shell at the repository root, with `MATHLIB_SRC` set to the same checkout used above.

~~~sh
set -euo pipefail
export MATHLIB_SRC=/tmp/plant-check/mathlib
stage=/tmp/plant-statement
mkdir "$stage"
mods="PlantBase PlantQuestion PlantStatement"
for m in $mods
do
  cp "topics/plant-optimality/lean/$m.lean" "$stage/"
done
source shared/lean/release-4.37.0/environment.sh "$stage"
cd "$stage"
for m in $mods
do
  "$tools/lean" -DwarningAsError=true -s 64000 -o "$m.olean" "$m.lean"
done
"$tools/leanexport" PlantStatement -- Economic.Claim > statement.ndjson
python3 -I - <<'PY'
import hashlib
from pathlib import Path
s = Path("statement.ndjson").read_bytes()
assert len(s) == 74318449
assert hashlib.sha256(s).hexdigest() == "ed876cd8c064b739f63fcb75eede72362260db639fa280ffeddf6355c36b85bb"
with open("/tmp/plant-check/solution.ndjson", "rb") as proof:
    assert proof.read(len(s)) == s
PY
~~~

## Proof archive

[Zenodo DOI 10.5281/zenodo.25293418](https://doi.org/10.5281/zenodo.25293418) archives the Lean sources at [verified commit 0ed40cc](https://github.com/ProgramComputer/open-math-research/commit/0ed40cceb69662b62acc71e423d8f1fa15533c28). The ZIP downloaded from the public record matched the rebuilt archive byte for byte. An independent agent checked the public files against the import closure and repository sources at that commit.

The proof-only package consists of the 11 Lean files in [lean](lean/). They import no additional repository proof modules. The shared build configuration, manuscript and reviews remain here. The candidate source ZIP was unpacked in a fresh directory and rebuilt with the same driver and pinned mathlib checkout. Its summary and complete proof export matched the original byte for byte.

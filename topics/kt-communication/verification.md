# Verification record for the fixed-network KT lower bound

**🟩 Full · Lean 4.37.0.** [`Split.resolution`](lean/KtResolution.lean) proves the separately specified [`Split.CommunicationQuestion`](lean/KtQuestion.lean). The mathematical question and choice of quantifiers come from [§VII of Ortega and Jafarkhani](https://arxiv.org/pdf/2510.15644v1#page=12) and the [authors' revision](https://github.com/TomasOrtega/DECO/blob/a49283923d11af5d0ae377f7584ec940b52c649e/tex/main.tex#L847-L855).

## What Lean checks

The assertion combines the admissibility of the fixed two-node matrix, an exponential lower bound on a family of finite horizons, necessary eventual per-round and cumulative communication bounds for prescribed schedules, and the negation of the bounded-schedule guarantee. A single legitimate endowment, Hilbert space, matrix and comparator suffice to disprove that guarantee.

* [Network](lean/KtNetwork.lean) uses real coordinate pairs and the explicit Euclidean length. Each loss must satisfy the convexity inequality for every interpolation, the global Lipschitz inequality and the subgradient inequality at its own node's prediction. The recursion starts at zero, subtracts this feedback and repeats the fixed linear averaging operation. The cost evaluates both losses at both predictions, then subtracts the mean loss at zero. Index $i$ denotes round $i+1$.
* [Loss and matrix checks](lean/KtLosses.lean) verify the matrix entries, positivity, symmetry, row and column sums, the action of the matrix in both coordinates and the sharp centered norm bound. The two vertices are connected. [Precommitted threshold](lean/KtPrecommit.lean) checks the maximum of two affine losses at the realized states.
* [KT potential](lean/KtPotential.lean) uses mathlib's real Gamma function and unit endowment. [Gamma comparisons](lean/KtGamma.lean) prove monotonicity and the shift inequality. [KT identities](lean/KtRules.lean) prove every field of the auxiliary `Rules` record for this potential. These fields are discharged inside the proof. No abstract KT identity is left as a hypothesis.
* [Stream](lean/KtWitness.lean), [prefix](lean/KtPrefix.lean), [split](lean/KtSplit.lean), [reversal](lean/KtTail.lean) and [diagonal estimates](lean/KtLevels.lean) give the trajectory bounds. [Combination](lean/KtCombine.lean) chooses the loss and feedback streams **before** quantifying over the gossip schedule. The cap applies only to the count at index $n$. The reversal loss continues beyond the tested horizon. [Growth](lean/KtGrowth.lean) converts the exponential estimate into a contradiction for too few exchanges and proves the quadratic sum bound.
* `Sublinear` asks for an upper bound $\epsilon T$ for all sufficiently large $T$ uniformly over legal inputs for each $\epsilon\gt 0$. The fixed comparator is zero. Every proposed schedule with a uniform sublinear regret guarantee for arbitrary comparators must meet this test. The theorem rules out even schedules that may choose zero gossip steps.

**Paper deductions.** The formal counterexample supplies valid feedback. The [manuscript](paper.tex) separately proves that the chosen gradients are unique locally and the losses vanish at zero. It also handles the extra round for a hindsight minimizer and discusses adaptive schedules. Lean proves the explicit eventual inequalities $8q(t)\gt t-1$ and $64\sum_{t=1}^T q(t)\ge T^2$. The sharper logarithmic term and the limiting coefficient $1/4$ are deductions on paper from the verified finite bound. No proof of the published sufficient schedule or any other protocol is claimed.

## Build and replay

Use Bash, Git, Python 3.10 or newer, `sha256sum` and the full stable Lean distribution. Run at the repository root, with a new output directory.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/kt-communication/lean/verify.sh /tmp/kt-check
cmp topics/kt-communication/audit.json /tmp/kt-check/summary.json
python3 -I topics/kt-communication/check.py
~~~

The [driver](lean/verify.sh) compiles all 15 modules, with the claim compiled before the construction. It uses the [shared environment](../../shared/lean/release-4.37.0/environment.sh) to build imported mathlib modules from source with the stable compiler and check package revisions against the lockfile. Set `MATHLIB_SRC` to reuse a clean checkout at the same revision. The [Linux workflow](../../.github/workflows/kt-communication.yml) starts without that checkout. The independent interval regression is separate from the logical proof.

| Dependency | Pin |
|---|---|
| [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) | `0c200c9b54fe785fbaeea52be8f47c60245788bc`, tag `v4.37.0-rc2`, rebuilt with stable Lean, [manifest](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json) |
| Lean exporter and default checker | Bundled with the pinned Lean release, export format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled checker pins](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt) |

With the driver environment set in the build directory, the replay commands are

~~~sh
leanexport KtResolution -- Split.resolution > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Split.resolution Split.CommunicationQuestion
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

## Outcomes

The local macOS arm64 build on 14 December 2026 produced the [checked export summary](audit.json). All 49,128 declarations were reachable from the final theorem. The [statement checker](../../shared/lean/release-4.37.0/check.py) required the exported theorem type to be exactly the named proposition and its definition to occur in the dependency closure. Lean reported

~~~text
'Split.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The export audit found exactly these axioms. There are no proof placeholders or custom axioms. The default kernel accepted the export. Nanoda reported 49,128 declarations with no errors. Lean4Lean reported 47,129 checked declarations. These are the respective checkers' counts. The export SHA-256 is `6bd9c2b57c05c8b37b84bee77405dfb78135f5aa78ab80e632b44bee8a185082`.

An [independent agent reconstruction](replication.md) checked the protocol and used Gamma reflection to verify the estimates. Seven capped instances and one uncapped control passed the exact interval regression. A [fresh blind agent reviewer](review.md) saw the anonymized argument, primary sources and all fifteen modules without earlier verdicts. Both reviews accepted the disproof and identified the paper-only conclusions above. No human peer review is claimed.

## Isolated statement comparison

A separate local build used only the four modules needed to state the question. The exported statement, including its definitions and dependencies, was an exact prefix of the verified theorem export through line 3,327,916. Its 179,582,069 bytes had SHA-256 `4a9caaeb067a9ea279ff763607aef5d32052fc537a5cd5fe317c562e44c9cdb4`. The type check above separately links the final theorem to this proposition.

To reproduce on the pinned release, run the main build first. Start the following in Bash at the repository root. Use a fresh output directory and set `MATHLIB_SRC` to the same checkout used for that build.

~~~sh
set -euo pipefail
export MATHLIB_SRC=/tmp/kt-check/mathlib
stage=/tmp/kt-statement
mkdir "$stage"
cp topics/kt-communication/lean/Kt{Network,Losses,Potential,Question}.lean "$stage/"
source shared/lean/release-4.37.0/environment.sh "$stage"
cd "$stage"
for m in KtNetwork KtLosses KtPotential KtQuestion
do
  "$tools/lean" -s 64000 -o "$m.olean" "$m.lean"
done
"$tools/leanexport" KtQuestion -- Split.CommunicationQuestion > statement.ndjson
python3 -I - <<'PY'
from pathlib import Path
import hashlib
s = Path("statement.ndjson").read_bytes()
assert hashlib.sha256(s).hexdigest() == "4a9caaeb067a9ea279ff763607aef5d32052fc537a5cd5fe317c562e44c9cdb4"
with open("/tmp/kt-check/solution.ndjson", "rb") as proof:
    assert proof.read(len(s)) == s
PY
~~~

## Hosted runs

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49468798117) on [research PR #551](https://github.com/ProgramComputer/open-math-research/pull/551) and the [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49468872247) on [publication PR #552](https://github.com/ProgramComputer/open-math-research/pull/552) each built the proof with stable Lean 4.37.0 and replayed the export with the three checkers. The downloaded audit files matched the local and ZIP rebuild summaries byte for byte. Lean 4.37.0 was the latest stable release at publication.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25224390](https://doi.org/10.5281/zenodo.25224390) archives the Lean sources at [verified commit 161e8ad](https://github.com/ProgramComputer/open-math-research/commit/161e8ad27afde9120b09929a22f4aaedb9e5a19c). The ZIP downloaded from the public record matched the rebuilt archive byte for byte. An independent agent checked the public files against the import closure and repository sources at that commit.

The proof-only ZIP contains exactly the 15 Lean source files reached from `KtResolution`. All project imports are local to the topic. The build configuration and review materials stay in the repository. A separate local rebuild from the extracted sources produced the identical export and passed all three kernel checks. The ZIP SHA-256 is `437e2a31d54377db61d1d1a858ead6d586c4ba79602eef154687e38162ecf2fb`. To check it, compare the extracted files with `topics/kt-communication/lean/*.lean` at the verified commit and rerun the driver with those files.

# Verification of the horizon-independent estimate

**🟨 Partial · Lean 4.37.0** for [Remark 12](https://arxiv.org/pdf/2005.12413v3#page=22). The separately specified proposition [`Gain.UniformGain`](lean/GainStatement.lean) chooses the threshold and two positive constants before all sequences. Horizon number $n(t)$ in the formalization means a solve of length $n(t)+1$. The first-input condition permits any optimal action. The formal variable $e$ bounds the squared estimation error, and $v$ denotes squared noise. A common state domain closed under every admitted control is explicit in the type of `Model.f`.

| File | Checked claim |
|---|---|
| [GainTail](lean/GainTail.lean) | Bellman contraction and a fixed number of copied controls, with arbitrary long residual horizons |
| [GainDrift](lean/GainDrift.lean) | Uniform one-step decrease up to the two squared error terms |
| [GainSum](lean/GainSum.lean) | Sum the two storage inequalities with a single positive weight |
| [GainSolution](lean/GainSolution.lean) | `Gain.uniform : Gain.UniformGain` for arbitrary changes of horizon above the threshold |

The Lean proof does not derive the Bellman recursion or estimates from the paper's dynamical system, identify an admissible continuation, prove invariance of observer estimates or formalize the boundary examples. See the [mathematical comparison](proof.md#instantiation-on-the-papers-domain) and [source audit](source-review.md).

## Reproduction

Use Bash, Git, `sha256sum`, Python 3.10 or newer and the full stable Lean distribution. From the repository root, with a fresh output path,

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/uniform-mpc/lean/verify.sh /tmp/mpc-audit
cmp topics/uniform-mpc/audit.json /tmp/mpc-audit/summary.json
~~~

The [driver](lean/verify.sh) uses the [shared release configuration](../../shared/lean/release-4.37.0/environment.sh). The December 14, 2026 local run used a clean existing checkout via `MATHLIB_SRC` at the same pinned revision. Its dependencies were checked against the lockfile. Lean [v4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` built mathlib [`0c200c9b54fe785fbaeea52be8f47c60245788bc`](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) from source. That revision is tagged `v4.37.0-rc2`. The stable compiler overrides the tag's default toolchain.

The driver builds each module with `lean -s 64000 -o Module.olean Module.lean`. In the staging directory using the configured paths it runs

~~~sh
leanexport GainSolution -- Gain.uniform > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Gain.uniform Gain.UniformGain
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

**Local result.** All five modules compiled. `#print axioms` listed only `propext`, `Classical.choice` and `Quot.sound`. The [export audit](audit.json) found the specified type, 9,010 reachable declarations and exactly those axioms. Lean's kernel accepted the export. [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) reported 9,010 declarations with no errors. [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) reported 8,217 checked declarations. Both are bundled with this Lean release. [Pinned checker sources](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt)

The local replay applies to the abstract theorem only.

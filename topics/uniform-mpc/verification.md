# Verification of the uniform noise gain result

**🟩 Full · Lean 4.37.0** for [`Gain.resolution`](lean/GainResolution.lean) against the separately defined [`Gain.Remark12`](lean/GainQuestion.lean). The proposition has three conjuncts. The scalar counterexample uses the unmodified ambient observer and optimization. The metric theorem gives the positive result for in-domain solves and a separate nearest-point variant.

## Scope

The [primary source](https://arxiv.org/pdf/2005.12413v3#page=22) leaves the extension of the prediction data outside $\mathbb W$ unspecified. The claims keep the same distinction as the [written proof](proof.md) and [counterexample](boundary.md). No argument rests on assuming the ambient conclusion of Lemma 2.

| Formal proposition | Exact coverage |
|---|---|
| `Gain.InDomain` | For every plant satisfying the metric hypotheses, start (38) at the estimate itself in the given state space. Two positive constants and a threshold precede all sequences, including the horizon sequence. |
| [`Gain.Tracking`](lean/GainClaim.lean) | The same bound after choosing any nearest admissible signal at each solve. Existence of a nearest point and a minimizing plan is proved. Only the state passed to the optimizer changes. |
| `Gain.Example.Obstruction` | The scalar data satisfy the source requirements. Every finite solve has a minimizer and an infinite closed loop exists. For every $n\ge1$ and horizon $n+1$, every closed-loop realization from zero with the specified noise forces unit residual and $G\ge n^2/4$ at time two. Even allowing $C$ to depend on the horizon, a uniform $G$ is impossible. |

In the positive result [`Plant`](lean/GainPlant.lean) uses a common admissible input space, weighted distances for (4), and the regulator equations. The comparison between weighted and unweighted squared distances is part of `Weight`. [`GainBounds`](lean/GainBounds.lean) converts (12) and the Lipschitz bounds and derives the one-step exosystem estimate directly from (35). The Lean theorem quantifies over the distances themselves. Identifying the metrics induced by positive definite $Q,R$ and using their extreme eigenvalues as comparison constants is the ordinary mathematical specialization described in [the proof](proof.md#apply-the-comparison-directly-to-the-control-system). No separate matrix spectral theorem is claimed here.

The observer interface is pathwise. It quantifies over every sequence satisfying (37a,b), with the norm of the measurement error as the scalar input. It needs neither the observer formula nor (37c) for the positive result. The scalar disproof uses unit weights and checks the actual observer formula and all of (37). Its plant, signal and output are real, so no matrix specialization is needed for the disproof.

## From definitions to conclusions

| Modules | Checked step |
|---|---|
| [Control](lean/GainControl.lean), [Bellman](lean/GainBellman.lean) | Recursive finite cost, minimization over all plans, attainment from compactness and continuity, dynamic programming |
| [Storage](lean/GainStorage.lean), [Geometry](lean/GainGeometry.lean) | Uniform value bound and dissipation from the regulation and incremental conditions, cost perturbations and state comparisons |
| [Intermediate statement](lean/GainStatement.lean), [Tail](lean/GainTail.lean), [Drift](lean/GainDrift.lean), [Sum](lean/GainSum.lean), [Solution](lean/GainSolution.lean) | Contraction over copied controls, arbitrary horizon changes and summation through both endpoints |
| [Tracking](lean/GainTracking.lean), [Resolution](lean/GainResolution.lean) | Instantiate the intermediate theorem, including projection error and the identity embedding for the original controller |
| [Scalar definitions](lean/GainExample.lean), [Requirements](lean/GainRequirements.lean), [Data check](lean/GainValid.lean) | Signal and control intervals, (2), (3), (12), (35), (36), (37), continuity and Lipschitz conditions |
| [Run](lean/GainRun.lean), [Optimizer](lean/GainOptimizer.lean), [Failure](lean/GainFailure.lean) | Infinite trajectory recursion, forced actions for all minimizers, and the time-two bound |

The proof supplies the intermediate value and storage bounds. They are not premises of the exported theorem. Each plan is indexed by natural numbers and only its first horizon-many entries affect its cost. Every finite input list extends to a plan because the input set is nonempty.

## Build and replay

From the repository root use Bash, Git, Python 3.10 or newer, `sha256sum`, and the full stable Lean distribution. The output directory must be new.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/uniform-mpc/lean/verify.sh /tmp/mpc-audit
cmp topics/uniform-mpc/audit.json /tmp/mpc-audit/summary.json
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.0/environment.sh) and the [Linux workflow](../../.github/workflows/uniform-mpc.yml). It builds the imported mathlib modules from source with the stable compiler, checks dependencies against the lockfile and rejects tracked changes in dependencies. To reuse an existing checkout, set `MATHLIB_SRC` to its absolute path. The local run used this option.

* [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.
* [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`, tag `v4.37.0-rc2`. The compiler override is deliberate. [Dependency lockfile](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json)
* Lean export format 3.1.0, bundled [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) and [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f). [Checker pins in the release](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt)

The driver builds each module with `lean -s 64000 -o Module.olean Module.lean`. With its paths configured and `release` set to the absolute shared release directory, the replay commands in the output directory are

~~~sh
leanexport GainResolution -- Gain.resolution > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Gain.resolution Gain.Remark12
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

## Audited result

On December 14, 2026, all 21 modules compiled locally on arm64 macOS. The final axiom report was

~~~text
'Gain.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The [export audit](audit.json) found 15,275 declarations, all reachable, and precisely these three axioms. The [statement comparison](../../shared/lean/release-4.37.0/check.py) requires the exported type to be exactly the specified proposition and checks that the proposition's definition appears in the dependency closure. The reviews below address the separate question of whether the proposition matches the mathematics.

Lean's default kernel accepted the exported solution. Nanoda reported 15,275 declarations with no errors and Lean4Lean reported 14,186 checked declarations. Those counts are the checkers' respective reports. The export SHA-256 was `544ff55601356c141b71cf2ebf13deb41308ed1b42828c70ddfb2f45e4442566`.

## Review history

All reviews were agent-assisted. No human peer review or refereed publication is claimed.

* The [initial review](initial-review.md) examined the earlier [averaging argument and examples](source-review.md) and the five-module intermediate theorem in the [first draft](https://github.com/ProgramComputer/open-math-research/commit/c2da37353196f68aa0a71505498678f698799340). Those supplementary examples are outside the formal claim.
* The [mathematical review](mathematical-review.md) and [scope review](statement-review.md) independently examined the anonymous [twenty-module draft](https://github.com/ProgramComputer/open-math-research/commit/7bf572056e1bbb85ab4a48092f2d1bd715d25746). The extra fixed-horizon estimate in the mathematical review is a paper check only.
* The scope review highlighted missing explicit continuity and comparison steps. The [revision](https://github.com/ProgramComputer/open-math-research/commit/149760469e65423878b1e0cc20347bb0dfe64bb6) checks 30 fields of `ValidData` including the comparison functions, root characterization and continuity. It adds the weighted comparisons and derives the bound from (35). A [fresh blind review](review.md) examined the revised formalization against the primary source.

## Hosted runs

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49462855010) on [research PR #543](https://github.com/ProgramComputer/open-math-research/pull/543) and the [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49463043252) on [publication PR #547](https://github.com/ProgramComputer/open-math-research/pull/547) each built the proof with stable Lean 4.37.0 and replayed the export with the three checkers. The downloaded audit files matched the local and ZIP rebuild summaries byte for byte. Lean 4.37.0 was the latest stable release at publication.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25222020](https://doi.org/10.5281/zenodo.25222020) archives the Lean sources at [verified commit 123239c](https://github.com/ProgramComputer/open-math-research/commit/123239c86e8d1e04a9c62bdccc2920dae75a6b3c). The ZIP downloaded from the public record matched the rebuilt archive byte for byte. An independent agent checked the public files against the import closure and repository sources at that commit.

A clean second build from the source ZIP gave the same export and audit summary. The ZIP SHA-256 is `d5e051ddc4ee948374930612d939d8668f5620e6b3ce01de5a0f79a3a364bd11`.

The archive contains only the 21 project Lean modules. The repository supplies the build configuration and the ISC license. To reproduce the source check, extract the ZIP into an empty directory, compare its files to `topics/uniform-mpc/lean/*.lean` at the verified commit and run the driver with those sources. There are no additional imported project modules.

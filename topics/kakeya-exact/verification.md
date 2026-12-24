# Verification of the planar Kakeya class theorem

**🟩 Full · Lean 4.37.1.** [`ExactGauge.resolution`](lean/ExactResolution.lean) has type [`ExactGauge.Claim`](lean/ExactQuestion.lean). It applies the stronger `ExactGauge.classification` in the same file, which proves both alternatives for the [series weights](lean/ExactProfile.lean).

## Statement and mathematical review

A separate agent wrote `ExactQuestion.lean` from [Molter and Rela's statement](https://arxiv.org/pdf/0904.2710v2#page=2). It imports only mathlib. It is independent of the scales, digit sequences, incidence bound and proof. The comparison concerns the original existence question. The stronger series criterion is our theorem.

- `Gauge` specifies right continuity at every nonnegative argument, monotonicity there and value zero at zero. This forces nonnegativity. Functions on the half-line extend arbitrarily to negative inputs.
- `Kakeya` requires compactness and a translated closed segment for every real unit vector. The product topology is the Euclidean topology. Pairwise distance bounds use the sum of squared coordinate differences. No assumption about area appears.
- `CoverCost` uses arbitrary countable families, including zero-diameter sets. Monotonicity lets one replace any diameter bound by the actual diameter. For nonnegative terms the sum is bounded by a constant exactly when all finite subsums are so bounded.
- `FiniteCost` requires a single budget at all positive scales. If the supremum of the infima is finite, a budget one larger suffices. The reverse follows by taking infima and then the supremum. `NullCost` requires covers at every positive scale and budget, exactly zero by the same definition. These predicates express the two measure properties directly. The comparison with the infimum terminology is a reading of the definitions. There is no dependency on a library theorem about Hausdorff measures.
- [Transfer](lean/ExactTransfer.lean) proves both cover reductions, including enlargement using right continuity. [Sampling](lean/ExactSample.lean), [incidence](lean/ExactIncidence.lean), [pixel density](lean/ExactDensity.lean) and [the lower bound](lean/ExactLower.lean) prove universal infinity for convergent series. [Packing](lean/ExactPacking.lean), [windows](lean/ExactWindows.lean), [subdivision](lean/ExactCell.lean), [window covers](lean/ExactWindowCover.lean) and [the construction](lean/ExactUpper.lean) give one compact null example for divergent series.
- The 17 original proof files here import [GaugeDefs](../kakeya-gauge/lean/GaugeDefs.lean), [GaugeGrowth](../kakeya-gauge/lean/GaugeGrowth.lean) and [GaugeTracks](../kakeya-gauge/lean/GaugeTracks.lean) from the earlier construction. Only these reusable modules are needed from that topic.
- An [independent reviewer](independent.md) reconstructed the argument from the sources. A [fresh blind reviewer](blind.md) received the original question, anonymized argument and Lean sources. Both were agent-assisted and found no gap. Neither report constitutes human peer review.

## Build and replay

Start at the repository root with an unused destination, Bash, Git, Python 3.10 or newer, `sha256sum` and a complete stable Lean distribution. With elan installed, run

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/kakeya-exact/lean/verify.sh /tmp/gauge-check
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.1/environment.sh) to check the compiler revision, clone the pinned mathlib tag and build the imported modules. It checks dependency revisions and tracked source cleanliness against the manifest. `MATHLIB_SRC` may point to a matching checkout. The [Linux workflow](../../.github/workflows/kakeya-exact.yml) sets `USE_MATHLIB_CACHE=1` to fetch available compiled imports before the build. The script defaults to a source build on a fresh checkout.

| Component | Exact revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib v4.37.1 and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Exporter and official checker | Lean release binaries, `lean4export` format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled revisions](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt) |

The driver compiles `ExactQuestion` first and exports `ExactGauge.Claim` before compiling any proof module. It then exports `ExactGauge.resolution` and requires the entire statement export to be a byte-for-byte prefix. The [closure audit](../../shared/lean/release-4.37.1/check.py) requires the theorem type to be the standalone constant itself, including its definition in the dependency graph. The exact exports are replayed with `leanchecker --from-export`, the independent Rust kernel `nanoda_bin` with [restricted axioms](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import`.

## Outcomes

On 19 December 2026 we checked the [latest stable release](https://github.com/leanprover/lean4/releases/latest) and rebuilt the 20 proof modules with warnings treated as errors on macOS arm64 using mathlib compiled from source. SHA-256 for `ExactQuestion.lean` was `848feda1d21cfd7b64c61b09d7ebea7ee2dc1fcbf50c0ece3c51405d7df41e1c`. The [statement export digest](statement-linux.txt) matches the first 36,253,602 bytes of the proof export. The [export audit](audit-linux.json) records SHA-256 `9b097bdd531361c93b7872b5cf8d1db15a0c1b59776466b6a698ad9b46cf4dbd`. All 19,369 declarations are reachable from the resolution, including the classification theorem. The allowed axioms are exactly those shown below.

~~~text
'ExactGauge.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExactGauge.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The default kernel accepted the proof. Nanoda checked 19,369 declarations without errors and Lean4Lean accepted the export with its own count of 18,129. No extra axioms or placeholders occur. The Linux workflow requires the same reference records.

~~~sh
cmp topics/kakeya-exact/audit-linux.json /tmp/gauge-check/summary.json
cmp topics/kakeya-exact/statement-linux.txt /tmp/gauge-check/statement.log
~~~

For a replay of the original 20-file archive, use the original verified Git commit for the build infrastructure. Extract the ZIP into an empty directory. Replace the 17 `Exact*.lean` files under `topics/kakeya-exact/lean/` and the three `Gauge*.lean` files of the same names under `topics/kakeya-gauge/lean/` with the extracted files. Run the driver above with a new output directory.

## Independent builds

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/50552177882) and [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/50552226583) repeated the checks on Linux x86-64. We downloaded both artifacts and compared their full `solution.ndjson` files with each other and with the macOS arm64 build using `cmp`. All three exports, axiom reports, statement digests and audit summaries matched byte for byte. All three kernels accepted each export.

## Original proof archive

[Zenodo DOI 10.5281/zenodo.25432421](https://doi.org/10.5281/zenodo.25432421) archives the twenty Lean proof files from [verified commit 4060f75](https://github.com/ProgramComputer/open-math-research/commit/4060f753533e15c9fdde9b208992436ead432585). The downloaded ZIP matched the checked archive byte for byte, with SHA-256 `a4729117f02e2375bac5ed8e0a826e1e07a478b0b5437de408dbd590f31e36b9`. The extracted sources passed a fresh build and replay. An independent agent compared the public files with the import closure and repository sources at that commit.

## Countable-cover corollary, 24 December 2026

**🟩 Full · Lean 4.37.1.** The [new module](lean/ExactSigma.lean) proves `ExactGauge.noSigmaFinite : ExactGauge.SigmaClaim`. It invokes the unchanged convergence implication of `classification`. Its conclusion excludes a sequence of arbitrary sets with individually finite costs covering the compact Kakeya set. The proof needs neither a common cost bound nor measurability. See the [source review](sigma-review.md).

The new proof multiplies the gauge directly. It never divides by the original gauge, so the preliminary positivity observation in the paper is unnecessary in Lean. The definition of `stepFactor` uses the first eligible lower endpoint. The two cover lemmas then combine the pieces without appealing to a library comparison of Hausdorff measures.

Use the same prerequisites and build command above. The driver now checks 21 Lean sources. After the original two exports it builds `ExactSigma`, audits the [separate corollary export](sigma-audit.json) and replays it in the same three kernels. From the repository root compare the audit with the reference.

~~~sh
cmp topics/kakeya-exact/sigma-audit.json /tmp/gauge-check/sigma-summary.json
~~~

The [research build](https://github.com/ProgramComputer/open-math-research/actions/runs/51612908245) used the pins listed above. It reproduced the original statement and resolution digests. The new export contains 19,868 reachable declarations and has SHA-256 `0e8c603b6cec8025bdd3cb2edf703fde57fcf85c73f0bcbe8dde445a5cf4c5e6`. Lean, Nanoda and Lean4Lean accepted it. The axiom audit printed

~~~text
'ExactGauge.noSigmaFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The macOS build also compiled all 21 modules with warnings as errors. Nanoda independently replayed the local corollary export. Missing cached mathlib artifacts were regenerated using the pinned checkout. The local corollary export matched the Linux digest. The source hashes for `ExactQuestion.lean` and `ExactResolution.lean` remain unchanged.

### Separate statement comparison

A separate agent wrote the following proposition from the original definitions without seeing the corollary file. This check uses the compiled output directory and the mathlib search path from the build. Run it in that directory with the same Lean installation and `LEAN_PATH`. Both examples passed. The first checks definitional equality, and the second uses the checked theorem at the independent type.

~~~sh
cat >Independent.lean <<'LEAN'
import ExactQuestion
import ExactProfile

namespace ExactGauge

def IndependentSigma : Prop :=
  ∀ h : ℝ → ℝ, Gauge h → Summable (weight h) →
    ∀ K : Set (ℝ × ℝ), Kakeya K →
      ¬ ∃ E : ℕ → Set (ℝ × ℝ), (∀ x ∈ K, ∃ n, x ∈ E n) ∧ ∀ n, FiniteCost (E n) h

end ExactGauge
LEAN
lean -DwarningAsError=true -o Independent.olean Independent.lean
cat >Compare.lean <<'LEAN'
import Independent
import ExactSigma
open ExactGauge
example : IndependentSigma = SigmaClaim := rfl
example : IndependentSigma := noSigmaFinite
#print axioms ExactGauge.noSigmaFinite
LEAN
lean -DwarningAsError=true Compare.lean
~~~

## Updated proof archive

[Zenodo DOI 10.5281/zenodo.25606067](https://doi.org/10.5281/zenodo.25606067) is the linked version with the countable-cover proof. The [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51614159794) reproduced both export hashes and all three kernel verdicts on [commit 4cf12a3](https://github.com/ProgramComputer/open-math-research/commit/4cf12a3d9ccb01943e6ad9b41ee41cd8d10741de). The public ZIP contains the same 20 Lean sources as the first version plus `ExactSigma.lean`. All 21 files match the verified commit byte for byte. The ZIP has SHA-256 `73ecec252e2c10138132ff11841a634ccd8310fd3937a47e8ff6a483a0e8209f`.

To rebuild this version, use the linked commit and the prerequisites above. Unpack the ZIP in an empty directory. Copy all 18 `Exact*.lean` files to `topics/kakeya-exact/lean/` and all three `Gauge*.lean` files to `topics/kakeya-gauge/lean/`. Run the build driver with a new output directory and compare the three audit files as shown above.

# Verification of online peak reduction with lossy storage

**26 December 2026.** Johnson, Bar-Noy, Liu and Feng state the conjecture in the [journal abstract](https://doi.org/10.1016/j.suscom.2011.05.001). See [the source comparison](literature.md) for the dated preprint, its Table 3 and the two implementation choices. The battery starts full. Capacity applies to energy retained after conversion, and the latest full start can be the present one.

## Statements and proof

The three propositions are specified in modules that import no proofs from this development. The driver exports them before compiling the proof modules. All use finite real-valued data indexed from zero. The known peak $D>0$ is attained. This implies the horizon $n$ is positive. The initial storage level is the capacity, possibly zero. No terminal reserve is imposed.

1. [Theorem 1](paper.pdf#page=3) is [`Shaving.harmonic_guarantee`](lean/BResolution.lean) of type [`Shaving.HarmonicGuarantee`](lean/BQuestion.lean). It gives the uniqueness and existence of the generalized averages, feasibility of both rules, the exact balance with actual purchases and the comparison with every feasible offline schedule. In the zero-based notation an interval is half open. The divisor for the rule starting at the latest full slot $s$ is $H_{n-s}$. Each rule uses its own recursively determined full slots. A constant efficiency recovers the original loss law. Both signed requests and the policy forbidding exports are included.
2. [Theorem 5](paper.pdf#page=5) is [`Shaving.Power.power_guarantee`](lean/BPowerResolution.lean) of type [`Shaving.Power.PowerGuarantee`](lean/BPower.lean). The proof checks the attained interval thresholds, the separate discharge limit and the supported withdrawal laws, including a fixed charging limit. Here requests must be nonnegative. The law may depend on the slot but is independent of the stored level.
3. [Proposition 6](paper.pdf#page=6) is [`Shaving.alternative_failures`](lean/BFailures.lean) of type [`Shaving.AlternativeFailures`](lean/BVariants.lean). The [computed trajectories](lean/BVariantTrace.lean) prove failure for every finite competitive factor under the two alternative conventions. These include the strictly prior reset for rule 2.b and the input cap before applying efficiency for both rules.

[The fractional increment bound](lean/BHarmonic.lean) and [its weighted form](lean/BWeights.lean) control [the withdrawal over a block](lean/BBlock.lean). The [state proof](lean/BState.lean) rules out a shortage. [`Shaving.real_buy`](lean/BTrim.lean) proves the actual purchase never exceeds the plan. [The offline proof](lean/BOffline.lean) applies the interval test to each comparator. Taking a largest online purchase in the pointwise bound gives the peak comparison, with no need to assume an optimizer. The argument on paper also proves existence of a minimizing comparator and recalls the deterministic lower bound. These last two arguments are outside the formal claim.

## Clean build and kernel replay

Use a clean checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access for the dependencies. The [Ubuntu workflow](../../.github/workflows/lossy-peak-reduction.yml) also pins the distribution checksum. Run each step from the repository root in the same shell.

1. Install the release. The [build environment](../../shared/lean/release-4.37.1/environment.sh) selects it, checks its revision, checks out mathlib and verifies dependency revisions against its lockfile.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

2. Build into a new directory. The optional cache fetch uses the locked mathlib dependencies. The script treats project warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/lossy-peak-reduction/lean/verify.sh "$out"
```

Expect a `PASS` for each of the three declarations above. [The driver](lean/verify.sh) compiles all 18 modules. The auditor checks each statement against the exact prefix of its proof, [checks the exported type and dependencies](../../shared/lean/release-4.37.1/check.py) and verifies the axioms. It runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import` separately for each solution.

3. Compare the SHA-256 records and declaration counts. Expect six silent comparisons with exit status zero.

```sh
set -e
t=topics/lossy-peak-reduction
for part in "" power- alt-
do
  cmp "$t/${part}export.json" "$out/${part}summary.json"
  cmp "$t/${part}statement.txt" "$out/${part}statement.log"
done
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The local macOS arm64 build used these pins with cached dependencies. All three theorems reported exactly `[propext, Classical.choice, Quot.sound]`. The export checker found the specified types and no unreachable declarations. The default Lean kernel, the independent Rust kernel Nanoda and Lean4Lean accepted every export. A second clean build in a new directory reproduced all six exports byte for byte. The Linux workflow requires exact matches to the recorded digests.

| Export and audit | Statement bytes matched | Reachable declarations and Nanoda count | Lean4Lean count |
|---|---:|---:|---:|
| [Threshold rules](export.json) | [35,099,721](statement.txt) | 10,507 | 9,625 |
| [Power limits](power-export.json) | [35,115,663](power-statement.txt) | 10,381 | 9,504 |
| [Alternative conventions](alt-export.json) | [35,686,028](alt-statement.txt) | 10,809 | 9,922 |

## Independent checks

The [independent mathematical review](independent.md) compares both rules with the original source. Its [addendum](companion-review.md) checks the additional results. A [fresh blind reviewer](blind-review.md) read the anonymized manuscript, checked the argument and exposition, reconstructed the two examples independently, then compared the Lean statements and rebuilt the 18 modules. The report includes the response to the wording concerns. These reviews are agent-assisted.

For exact numerical checks, use Python 3.10 or later with assertions enabled and the standard library. From the repository root run

```sh
python3 -B topics/lossy-peak-reduction/independent.py
python3 -B topics/lossy-peak-reduction/verify_conventions.py
```

The first script reported `PASS: 5160 instances, 20640 online runs`. The second ended with `All six exact comparisons passed.` These finite checks helped test the conventions. The theorem for all lengths follows from the proof above.

## Manuscript

The clean Tectonic build produced eight pages. The final inspection checked the typeset formulas, the six-slot trajectory table and the references. Automated DOI requests for the 2008 conference paper and the 2021 e-Energy paper returned HTTP 302 and 403 respectively. Crossref confirmed the [2008 metadata](https://api.crossref.org/works/10.1007/978-3-540-68552-4_15) and the [2021 metadata](https://api.crossref.org/works/10.1145/3447555.3464857), including the authors, titles and page ranges. The bibliography retains both DOI strings and links to the accessible papers.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25650474](https://doi.org/10.5281/zenodo.25650474) contains all 18 checked Lean files from [commit 9f35891](https://github.com/ProgramComputer/open-math-research/commit/9f35891b51514bc6d07fc027c9e453d9638c9a70). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51916188629) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51916525195) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `d50640ae317899b3f4c2973b0edefe6418fbfc3623ffc7252d736e515d98bc29`. The [independent archive review](archive-review.md) matched all 18 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 18 Lean files with the sources in `topics/lossy-peak-reduction/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

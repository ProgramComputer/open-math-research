# Verification of the planar gauge construction

**🟩 Full · Lean 4.37.1.** [`Needle.resolution`](lean/GaugeResolution.lean) proves [`Needle.Claim`](lean/GaugeQuestion.lean). The statement is independent of the slope encoding, block assignment, disk budget and proof tactics.

## Comparison with the original question

- [Chen, Yan and Zhong, pp. 1–2](https://arxiv.org/pdf/2304.03633v2#page=2) ask whether a compact Lebesgue-null subset of the plane containing a unit segment in every direction can have zero Hausdorff measure at the logarithmic gauge. The existential set precedes every direction and every covering budget. The stronger iterated-logarithm gauge is checked on the very same covers.
- The plane is the product of two real lines, with product topology and Lebesgue volume. Directions satisfy $u^2+v^2=1$. Each starting point works for the entire closed parameter interval $[0,1]$. An open Euclidean disk is given by the squared-distance inequality with radius $d/2$. No metric convention for balls in the product type is used.
- For each positive scale and budget the specification supplies finitely many disks whose positive diameters are strictly below the scale and $e^{-1}$. Each of the two sums is below budget. Finite covers are admissible countable covers, and all sufficiently small costs are nonnegative. This is a direct witness for zero Hausdorff measure by the covering definition. It requires no postulated equivalence with a library gauge function.
- [`GaugeTracks`](lean/GaugeTracks.lean) proves compactness, slopes and prefix control. [`GaugeBlocks`](lean/GaugeBlocks.lean) chooses a single sequence. [`GaugeGrowth`](lean/GaugeGrowth.lean), [`GaugeCell`](lean/GaugeCell.lean), [`GaugeUnion`](lean/GaugeUnion.lean) and [`GaugeSweep`](lean/GaugeSweep.lean) prove the bounds and sum the covers. [`GaugePlane`](lean/GaugePlane.lean) handles the second coordinate chart, orientation, volume and both costs. [`GaugeDefs`](lean/GaugeDefs.lean) contains auxiliary definitions and a grid lemma.
- Two independent agent-assisted reviews checked the [written argument](proof.md), quantifiers and formal scope. The [first reviewer](independent.md) also obtained a smaller tail constant by summing the remaining geometric series directly. The [fresh blind reviewer](blind.md) received the source question, anonymous manuscript and verification files without authorship or earlier verdicts. Neither review substitutes for kernel replay or external peer review. The universal statement for exponents above one is outside this formalization.

## Build and replay

Start at the repository root with an unused destination, Bash, Git, Python 3.10 or newer, `sha256sum` and a complete stable Lean distribution. With elan installed, run

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
export LEAN_NUM_THREADS=4
bash topics/kakeya-gauge/lean/verify.sh /tmp/gauge-check
~~~

The [driver](lean/verify.sh) uses the [shared environment](../../shared/lean/release-4.37.1/environment.sh) to check the compiler revision, clone the pinned mathlib tag and build the imported modules. It checks dependency revisions and tracked source cleanliness against the manifest. `MATHLIB_SRC` may point to a matching checkout. The [Linux workflow](../../.github/workflows/kakeya-gauge.yml) sets `USE_MATHLIB_CACHE=1` to fetch available compiled imports before the build. The script defaults to a source build on a fresh checkout.

| Component | Exact revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib v4.37.1 and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Exporter and official checker | Lean release binaries, `lean4export` format 3.1.0 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f`, [bundled revisions](https://github.com/leanprover/lean4/blob/v4.37.1/src/CMakeLists.txt) |

The driver compiles `GaugeQuestion` first and exports `Needle.Claim` before compiling any proof module. It then exports `Needle.resolution` and requires the entire statement export to be a byte-for-byte prefix. The [closure audit](../../shared/lean/release-4.37.1/check.py) requires the theorem type to be the standalone constant itself, including its definition in the dependency graph. The exact exports are replayed with `leanchecker --from-export`, the independent Rust kernel `nanoda_bin` with [restricted axioms](../../shared/lean/release-4.37.1/nanoda.json), and `lean4lean --import`.

## Outcomes

The [19 December 2026 Linux x86-64 run](https://github.com/ProgramComputer/open-math-research/actions/runs/50548652951) built all ten proof files with warnings treated as errors. The standalone source SHA-256 is `1995b183ce9fe4e3f382fb5e96f3fd45e30bd87bf7a6c6aafc5bc393a49c0a33`. The [standalone export](statement-linux.txt) is the first 168,066,051 bytes of the solution. Its SHA-256 is `86ec65ee91433e067c57defb5fe7b4ce0487139755db24ab0061ce322b8648f2`. The [full export audit](audit-linux.json) records SHA-256 `8a138c4698e93099a0db7df5765f7df12543839612c7217aca25125f6809ee1b`. All 35,072 declarations are reachable. The axiom report reads

~~~text
'Needle.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's checker accepted the export. Nanoda checked 35,072 declarations without errors. Lean4Lean accepted it and reported its own count of 33,285. The proof uses no placeholders or extra axioms. On Linux x86-64 compare both records with

~~~sh
cmp topics/kakeya-gauge/audit-linux.json /tmp/gauge-check/summary.json
cmp topics/kakeya-gauge/statement-linux.txt /tmp/gauge-check/statement.log
~~~

## Independent builds

The [final research build](https://github.com/ProgramComputer/open-math-research/actions/runs/50549171453) and [publication build](https://github.com/ProgramComputer/open-math-research/actions/runs/50549215432) each repeated the Linux check above. Both downloaded exports and the macOS arm64 build from mathlib source were byte-identical to the first Linux export. All three checkers accepted the macOS export. The same two `cmp` commands apply on both tested platforms.

For an archive replay, use the verification scripts at the linked commit, replace the ten `.lean` files under `topics/kakeya-gauge/lean/` with the extracted files and rerun the driver in a fresh output directory. The archive contains no dependencies beyond the proof sources themselves. The pinned checkout supplies the build scripts and fetches mathlib.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25431827](https://doi.org/10.5281/zenodo.25431827) archives the ten Lean proof files from [verified commit 3f104ff](https://github.com/ProgramComputer/open-math-research/commit/3f104ffc19e3a4921991d3b73ce42c8731c3330d). The downloaded ZIP matched the checked archive byte for byte, with SHA-256 `7e5852f6ca65b524ccc82a9f0ce82a170eed528b405355ef3a833ab17ea53110`. The extracted sources passed a fresh build and replay. An independent agent compared the public files with the import closure and repository sources at that commit.

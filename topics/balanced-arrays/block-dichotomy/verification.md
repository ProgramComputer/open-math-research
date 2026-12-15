# Verification of the two-block theorem

**🟩 Full · Lean 4.37.0.** The [written theorem](proof.md) and the [independent specification](lean/BlockClaim.lean) concern arrays with mutually exclusive blocks. The [original uniform-cap question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) remains open.

## Scope

The [array definition](lean/BlockStatement.lean) uses a set of labeled rows for every labeled binary column. `legal` requires both column families to have quota $k$, bounds the special load at each row and excludes all mixed rows. `count` takes the cardinality of the resulting subtype, so no row is assigned a color when it is empty. `poly` is a polynomial over the reals. The exported theorem is [`Blocks.dichotomy : Blocks.FullStatement`](lean/BlockSolution.lean).

| Component | What the proof checks |
|---|---|
| [Counting](lean/BlockCount.lean) | Capacity, cyclic placement, and both counting bounds on actual arrays |
| [Divisible case](lean/BlockArithmetic.lean) | Exact support cutoff and strict log-concavity of the binomial bases |
| [Nondivisible case](lean/BlockSlack.lean) | A strict drop in the increments, periodic translation, factorial estimates and reversal |
| [Amplification](lean/BlockGrowth.lean) | A simultaneous progression of bad indices at every large height and an integer width bound |
| [Positive root test](lean/BlockPositive.lean) | Sign changes, continuity and strictly ordered witnesses to the negative roots |
| [Negative root test](lean/BlockNegative.lean) | A reversed coefficient inequality precludes splitting over the reals |
| [Final theorem](lean/BlockSolution.lean) | All coefficients, including vanishing above the cutoff, exact degree, splitting equivalence, both quantitative conclusions |

The specification counts indices $h=0,\ldots,M$ for $H=M+1$ in the written theorem. The threshold on $L$ may depend on $n$. In the negative case the progression is fixed before the multiplier and width are chosen. In the positive case the strictly ordered witnesses give as many distinct negative roots as the degree, hence simplicity. In the negative case failure to split over the reals is the formal conclusion. Existence of a conjugate pair is the usual equivalent interpretation for a real polynomial.

A fresh [blind agent review](review.md) compared the anonymous proof, all nine source modules and the primary question. It found no substantive mathematical or specification gap. After the verdict the reviewer clarified that this theorem makes no claim to settle the uniform-cap case. The separate [finite example](example.md) is an integer computation outside the Lean statement.

## Build and replay

From a clean checkout use Bash, Git, Python 3.10 or newer, `sha256sum` and the full stable Lean distribution. Choose an unused output directory. The [driver](lean/verify.sh) stages the sources and invokes the [shared environment](../../../shared/lean/release-4.37.0/environment.sh). The [Linux workflow](../../../.github/workflows/block-dichotomy.yml) pins the distribution by SHA-256.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/balanced-arrays/block-dichotomy/lean/verify.sh /tmp/blocks-audit
~~~

* [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) from December 14, 2026 UTC, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, the latest stable release at publication.
* [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`, source tag `v4.37.0-rc2`. The driver overrides its RC toolchain, builds with stable 4.37.0, checks the [lockfile](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json) revisions and checks for tracked changes.
* Lean's release includes `leanexport` 3.1.0, `leanchecker`, Rust [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) at `8de7e0c4ed3052745a7f8725164efd9e76d84c56` and [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) at `456abe5015fc8f54ea595561fc39523d7733c93f`. [Checker versions](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt)

The driver runs `lean -s 64000 -o Module.olean Module.lean` for each module in dependency order. With its configured paths and `release` set to the absolute path of `shared/lean/release-4.37.0`, the replay commands in the output directory are

~~~sh
leanexport BlockSolution -- Blocks.dichotomy > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Blocks.dichotomy Blocks.FullStatement
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

The [statement checker](../../../shared/lean/release-4.37.0/check.py) requires the exact specification constant as the theorem type and checks for both the proof and the specification definition. The [dependency audit](../../../shared/lean/publication/audit_export.py) walks the export and restricts axioms. The specification imports the array definitions and mathlib only. The separate source review checked that the specification itself expresses the written theorem.

## Outcomes

On December 14, 2026, US Central time, the Apple Silicon build used `MATHLIB_SRC=/private/tmp/omr14/mathlib bash topics/balanced-arrays/block-dichotomy/lean/verify.sh /private/tmp/omr16/stable`. This reused the pinned source checkout. [Source commit](https://github.com/ProgramComputer/open-math-research/commit/cd2e0a61e960097fcd1204aa75df02c48c67f4b0) · [Machine-readable summary](audit.json)

| Check | Observed outcome |
|---|---|
| Nine Lean modules | All compiled without diagnostics |
| Printed axioms and independent dependency walk | `propext`, `Classical.choice` and `Quot.sound` only |
| Export | 17,267 reachable declarations of 17,267, exact specification match |
| Official checker and local `leanchecker-paranoid --from-export solution.ndjson` | Both accepted |
| Nanoda | `Checked 17267 declarations with no errors` |
| Lean4Lean | `checked 16140 declarations` |

[Lean4Lean](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Replay.lean#L192-L210) counts each inductive block once and [bundles the four quotient names](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Main.lean#L109-L116). The export has 600 constructors and 524 recursors. Thus $16140+600+524+3=17267$. The SHA-256 of the export was `af84e949c8512fa4dcf5d5577b99176abd44a7cd3464489e89873a9575db3c76`.

The [Ubuntu research build](https://github.com/ProgramComputer/open-math-research/actions/runs/49455206690) passed on [cd2e0a6](https://github.com/ProgramComputer/open-math-research/commit/cd2e0a61e960097fcd1204aa75df02c48c67f4b0). Its three checker logs reported success. The downloaded audit summary matched both local runs byte for byte, including the export digest. [Research PR #538](https://github.com/ProgramComputer/open-math-research/pull/538)

The [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49457160800) on [the published proof commit](https://github.com/ProgramComputer/open-math-research/commit/0bfb8730cbc31ee7d3ac3fc4963c3558e2377e6f) passed. The downloaded summary matched both previous runs byte for byte, including the export digest. [Publication PR #539](https://github.com/ProgramComputer/open-math-research/pull/539)

## Proof archive

[Zenodo DOI 10.5281/zenodo.25221209](https://doi.org/10.5281/zenodo.25221209) archives the nine Lean modules at [verified commit 0bfb873](https://github.com/ProgramComputer/open-math-research/commit/0bfb8730cbc31ee7d3ac3fc4963c3558e2377e6f). The ZIP downloaded from the public record matched the rebuilt archive byte for byte.

The ZIP contains the nine imported project Lean source files. All other imports are from mathlib. The ISC license is in the ZIP comment. The archive SHA-256 is `387f894725de73928871e70e93f8c1bb278efd8fbbc63dbb1e1b7c4c3765757e`. Each source matched its blind-review copy byte for byte. Rebuilding the extracted files in a directory with just the driver and shared checker scripts reproduced the exported proof byte for byte and passed all three replays. To repeat this, extract the sources into `topics/balanced-arrays/block-dichotomy/lean/` alongside the driver in the verified checkout and run the commands above.

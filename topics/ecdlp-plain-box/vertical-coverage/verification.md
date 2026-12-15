# Verification of the fixed-coefficient exception bound

**🟩 Full · Lean 4.37.0** for the integer inequality in the [theorem](proof.md). The claim is a partial result on [#467](https://github.com/ProgramComputer/open-math-research/issues/467).

## Statement and review

[`Prescribed.Statement`](lean/VerticalStatement.lean) is specified in a standalone module importing only mathlib. It filters the entire affine plane by the target equation and existence of both input points, their membership and inequality conditions on abscissas, and the two chord coordinates. It counts distinct targets, without selecting preferred ordinates or discarding equal cubic values. The main endpoint [`Vertical.coverage`](lean/VerticalSolution.lean) has exactly this type.

A fresh agent reviewed an anonymized proof and the nine sources against [Kaarelson v2, §11, problem 1](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=56). The [blind report](blind-review.md) found no gap. The written argument now explicitly says the collision is at the same shift. Subsequent edits to the report normalize Markdown math. The Lean sources reviewed and checked agree byte for byte. The group-law interpretation on nonsingular curves, the real-threshold consequence and the illustrative examples are outside the Lean theorem.

## Pins

* [Stable Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0), commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, released December 14, 2026 UTC. The macOS arm64 release archive had SHA-256 `c2873ef9f2c3432ce57ae33a5a177cc5bb3a1e7d566c154ba3af5b85f0c68676`. The [Linux workflow](../../../.github/workflows/vertical-coverage.yml) pins the corresponding Linux archive hash.
* [mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) with its [dependency manifest](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json). The source tag is `v4.37.0-rc2`. The [build environment](../../../shared/lean/release-4.37.0/environment.sh) overrides the upstream toolchain and builds the imported dependencies from source using **stable 4.37.0**. No RC binaries or RC mathlib cache are needed.
* `leanexport` 3.1.0 and `leanchecker` from the same stable release. The independent Rust checker is [Nanoda `8de7e0c4ed3052745a7f8725164efd9e76d84c56`](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56), [bundled by Lean](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt) and run with the [restricted axiom configuration](../../../shared/lean/release-4.37.0/nanoda.json).

## Build and replay

Use Git, Bash, Python 3.10 or newer, `sha256sum` and the stable Lean distribution, including its release checkers. Run at the repository root with a fresh output directory. With elan, install the toolchain first. A direct Lean installation on `PATH` also works.

```sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/ecdlp-plain-box/vertical-coverage/lean/verify.sh /tmp/coverage-audit
```

The [driver](lean/verify.sh) stages seven [topic modules](lean/) and [PrimeCorrelation](../../../shared/lean/finite-fiber-counts/PrimeCorrelation.lean) and [VerticalMoment](../../../shared/lean/finite-fiber-counts/VerticalMoment.lean). It builds mathlib imports with `lake build +Module:olean` for each imported module, calls `lean -s 64000 -o Module.olean Module.lean` in dependency order, and checks the printed axioms. The following steps run in the staged directory with the driver’s Lean path and absolute release directory.

```sh
leanexport VerticalSolution -- Vertical.coverage > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Vertical.coverage Prescribed.Statement
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
```

The [comparison](../../../shared/lean/release-4.37.0/check.py) uses the [declaration reader](../../../shared/lean/publication/audit_export.py). It requires the definition of the specification and a theorem with a proof body whose type expression is the specification constant. It traverses the transitive dependencies, checks the axiom allowlist and reports a digest. A separate reading of the specification against the mathematics is essential for interpreting this test.

## Outcomes

On December 14, 2026 (US Central), the local stable run used a fresh source build at the stated mathlib pin and then `MATHLIB_SRC=/private/tmp/omr14/mathlib bash topics/ecdlp-plain-box/vertical-coverage/lean/verify.sh /private/tmp/omr14/recheck`. The optional variable reuses that exact dependency checkout. [Research source commit](https://github.com/ProgramComputer/open-math-research/commit/bdeac73371d78cef7f526602a356f0907e6c69d9).

| Check | Local outcome |
|---|---|
| Nine Lean modules | Passed. Warnings concerned deprecated conditional rewrite names and a redundant tactic in a shared module. |
| `#print axioms Vertical.coverage` | `propext`, `Classical.choice` and `Quot.sound` only |
| Export comparison | Exact type `Vertical.coverage : Prescribed.Statement` |
| Transitive closure | All 16,392 exported declarations reachable, same three axioms |
| Official kernel | `Lean default kernel accepts the solution` |
| Independent Nanoda | `Checked 16392 declarations with no errors` |

The [local machine-readable summary](audit.json) gives export SHA-256 `950df529100d64776978d933ed80448c733cd6271e109ce56f2956156d28d07d`. There were no admitted proof steps. The earlier development build on Lean 4.33.1 also passed. The [finite checks](examples.md) are separate from kernel verification.

## Hosted verification

The [Linux research run](https://github.com/ProgramComputer/open-math-research/actions/runs/49435466874) compiled the proof at `bdeac73371d78cef7f526602a356f0907e6c69d9` on Ubuntu 24.04 x86-64. The official kernel, Nanoda, axiom inventory and statement comparison all passed. The downloaded `summary.json` matched the macOS summary byte for byte, including the proof export digest. Later documentation and example files leave the checked sources and verifier unchanged.

The [Linux publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/49436526168) at [7d28127](https://github.com/ProgramComputer/open-math-research/commit/7d28127ce0768c173a8ae0ff94f02c433a4ffeb9) also passed all four checks. Its downloaded summary was byte-identical to the local and research summaries. Only the verification record changed before integration. [Research PR #530](https://github.com/ProgramComputer/open-math-research/pull/530) · [Publication PR #531](https://github.com/ProgramComputer/open-math-research/pull/531)

## Additional local replay

The same stable distribution includes [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) from tag `lean4-bundle-4.35` and the paranoid build of the official checker. From the output directory, with the release binaries on `PATH`, both commands exited successfully.

```sh
leanchecker-paranoid --from-export solution.ndjson
lean4lean --import solution.ndjson
```

The paranoid checker printed `Lean default kernel accepts the solution`. Lean4Lean printed `checked 15334 declarations`. Its [importer](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Main.lean#L109-L116) installs the four quotient declarations as one, and its [replay](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Replay.lean#L192-L210) counts an inductive block once. Counting the 559 constructors, 496 recursors and three extra quotient names separately gives $15334+559+496+3=16392$. These additional checks used the exported file. Direct import of 4.37 binary module files by this bundled Lean4Lean version encounters an incompatible header.

## Source-only ZIP

The [version-specific Zenodo archive, 10.5281/zenodo.25218309](https://doi.org/10.5281/zenodo.25218309) contains the checked sources at [main commit 23cb0a342847b80db69aa1b258ba78b12d83db22](https://github.com/ProgramComputer/open-math-research/commit/23cb0a342847b80db69aa1b258ba78b12d83db22). The public download matched the rebuilt ZIP byte for byte on December 15, 2026 UTC.

The ZIP contains the nine Lean files with their module names at the top level. Its SHA-256 is `a145daf874e861cfa69b29a8e7102af923be785c3265ff2f1bf29885d63f1a2b`. The ZIP comment carries the ISC license. The files were compared byte for byte with the reviewed and compiled sources. Rebuilding from the ZIP in a directory containing only the build scripts and shared checker code produced the same local export digest and both kernels accepted it.

To check the ZIP against the files at the verified commit, set `archive` to the downloaded ZIP’s absolute path. Run at that commit from the repository root before following the build instructions above.

```sh
set -eu
d=$(mktemp -d)
unzip -q "$archive" -d "$d"
for f in topics/ecdlp-plain-box/vertical-coverage/lean/*.lean \
  shared/lean/finite-fiber-counts/PrimeCorrelation.lean \
  shared/lean/finite-fiber-counts/VerticalMoment.lean
do
  cmp "$f" "$d/$(basename "$f")"
done
test "$(find "$d" -type f | wc -l)" -eq 9
```

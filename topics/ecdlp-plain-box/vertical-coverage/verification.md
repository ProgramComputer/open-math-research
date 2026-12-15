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

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/ecdlp-plain-box/vertical-coverage/lean/verify.sh /tmp/coverage-audit
~~~

The [driver](lean/verify.sh) stages seven [topic modules](lean/) and [PrimeCorrelation](../../../shared/lean/finite-fiber-counts/PrimeCorrelation.lean) and [VerticalMoment](../../../shared/lean/finite-fiber-counts/VerticalMoment.lean). It builds mathlib imports with `lake build +Module:olean` for each imported module, calls `lean -s 64000 -o Module.olean Module.lean` in dependency order, and checks the printed axioms. The following steps run in the staged directory with the driver’s Lean path and absolute release directory.

~~~sh
leanexport VerticalSolution -- Vertical.coverage > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Vertical.coverage Prescribed.Statement
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
~~~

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

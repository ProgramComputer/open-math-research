# Verification of the coefficient theorem

**🟩 Full · Lean 4.37.0** for the [coefficient theorem](proof.md). The [permutation application](application.md) has **🟨 Partial · Lean 4.37.0** coverage. Its coefficient comparison is checked. The Weyl specialization, interlacing of the refined Eulerian basis and final root argument are written mathematics.

## Specification and coverage

[TransferStatement.lean](lean/TransferStatement.lean) imports only mathlib. It represents a product by a finite list of linear forms, each a list of weighted labels. `expand` takes every choice of one term per factor. `word` assigns each free label a weakly increasing binary string on its occurrences. There is one such string of each possible weight, giving the whole-power geometric sum. This is a direct encoding of the product expansion. Rows are indexed by all integers.

The [exported theorem](lean/TransferSolution.lean) is `Transfer.simultaneous : Transfer.FullStatement`. It asserts the one-factor upper and lower bounds, all three comparisons for a single free label, arbitrary simultaneous increases with any extra factors, log-concavity and no internal zeros. It applies over a commutative semiring with `LinearOrder`, `IsStrictOrderedRing` and `CanonicallyOrderedAdd`. Separate local type checks instantiated it at both `ℕ` and `NNReal`.

The [blind reviewer](blind-review.md) checked the anonymized argument, all seven Lean modules and the written application against [Alexandersson's question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture). That agent found no substantive gap. The review was a source and mathematics audit. The kernel runs below were separate. The reviewer also independently evaluated 351 specializations.

## Build and replay

The [driver](lean/verify.sh) uses the shared [release setup](../../../shared/lean/release-4.37.0/environment.sh) and [export checker](../../../shared/lean/release-4.37.0/check.py). It stages the seven modules, checks pins and builds the required mathlib imports. Use Bash, Git, Python 3.10 or newer, `sha256sum` and the full stable Lean distribution. From the repository root choose a fresh output path. With a direct installation on `PATH` the elan installation line is unnecessary.

~~~sh
elan toolchain install leanprover/lean4:v4.37.0
export LEAN_NUM_THREADS=4
bash topics/lascoux/linear-transfer/lean/verify.sh /tmp/linear-audit
~~~

* [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0), stable release from December 14, 2026 UTC, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The [workflow](../../../.github/workflows/linear-transfer.yml) pins the Linux distribution by SHA-256.
* [mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) at `0c200c9b54fe785fbaeea52be8f47c60245788bc` with its [locked dependencies](https://github.com/leanprover-community/mathlib4/blob/0c200c9b54fe785fbaeea52be8f47c60245788bc/lake-manifest.json). Its source tag is `v4.37.0-rc2`. The release setup overrides that checkout's toolchain and compiles its imports with stable Lean 4.37.0.
* The release includes `leanexport` 3.1.0, `leanchecker`, Rust [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) at `8de7e0c4ed3052745a7f8725164efd9e76d84c56` and [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) at `456abe5015fc8f54ea595561fc39523d7733c93f`. See the [upstream checker pins](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt).

The driver runs `lean -s 64000 -o Module.olean Module.lean` for each module in dependency order. It performs the following checks in the output directory using its configured Lean path and absolute `release` directory.

~~~sh
leanexport TransferSolution -- Transfer.simultaneous > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Transfer.simultaneous Transfer.FullStatement
leanchecker --from-export solution.ndjson
nanoda_bin "$release/nanoda.json" < solution.ndjson
lean4lean --import solution.ndjson
~~~

The checker requires the exact specification constant as the theorem type, a body for the theorem and the definition of that constant. The [dependency reader](../../../shared/lean/publication/audit_export.py) traces the declaration closure. Nanoda uses [the restricted axiom configuration](../../../shared/lean/release-4.37.0/nanoda.json).

## Results

The December 14, 2026 local run on Apple Silicon used `MATHLIB_SRC=/private/tmp/omr14/mathlib bash topics/lascoux/linear-transfer/lean/verify.sh /private/tmp/omr15/stable`. This reused the pinned source checkout. [Checked research sources](https://github.com/ProgramComputer/open-math-research/commit/934ca7d601e07b8bbe21f2da2c804fb03618f59b) · [Machine-readable summary](audit.json)

| Check | Outcome |
|---|---|
| Seven Lean files | All compiled without diagnostics |
| Printed axioms of `Transfer.coefficient_order` and `Transfer.simultaneous` | `propext`, `Classical.choice`, `Quot.sound` only |
| Statement comparison | Exact type `Transfer.simultaneous : Transfer.FullStatement` |
| Dependency audit | 3,006 reachable declarations of 3,006 exported, same three axioms |
| Official checker and additional local `leanchecker-paranoid --from-export solution.ndjson` | Both accepted |
| Nanoda | `Checked 3006 declarations with no errors` |
| Lean4Lean | `checked 2601 declarations` |

The [Lean4Lean importer](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Main.lean#L109-L116) bundles four quotient names into one declaration. Its [replay](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Replay.lean#L192-L210) also counts an inductive block once. This export has 212 constructors and 190 recursors. Thus $2601+3+212+190=3006$. The export SHA-256 is `a0875dfad050b9e893884cb725cd04276fbe4ba35ef39f164a901f403ff80fab`.

### Hosted runs

The [research workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49445917898) on Ubuntu 24.04 x86-64 passed at [934ca7d](https://github.com/ProgramComputer/open-math-research/commit/934ca7d601e07b8bbe21f2da2c804fb03618f59b). All three replay logs reported success. The downloaded summary matched the macOS summary byte for byte, including the export digest. [Research PR #534](https://github.com/ProgramComputer/open-math-research/pull/534)

The [publication workflow](https://github.com/ProgramComputer/open-math-research/actions/runs/49446908406) passed at [4939274](https://github.com/ProgramComputer/open-math-research/commit/493927403026506d4bea4045f629da214ae51a24). The downloaded summary matched the research and macOS summaries byte for byte, including the proof export digest. [Publication PR #535](https://github.com/ProgramComputer/open-math-research/pull/535)

## Finite checks

From this directory run the two scripts with assertions enabled.

~~~sh
python3 -I check_coefficients.py > /tmp/coefficient-checks.json
cmp coefficient-checks.json /tmp/coefficient-checks.json
python3 -I check_application.py > /tmp/application-checks.json
cmp application-checks.json /tmp/application-checks.json
~~~

[Direct geometric convolution](check_coefficients.py) enumerated multisets of linear factors, including zero forms. It used three variables with weights 0–1 through five factors or 0–2 through three factors, and four variables with weights 0–1 through three factors. Across these overlapping runs the [totals](coefficient-checks.json) were 6,316 product instances, 222,858 rows, 2,187,918 strict state increases and 601,182 one-factor deletion comparisons in both directions. Equal coefficients are allowed in the inequalities.

[Direct isobaric evaluation](check_application.py) matched the finite-difference formula on all 309 interpolation values through size six. Integer signed remainders certified all 146 strict comparisons in sizes three through eight. Size two gave two constants. [Results](application-checks.json)

## Proof archive

[Zenodo DOI 10.5281/zenodo.25219386](https://doi.org/10.5281/zenodo.25219386) archives the seven Lean modules at [verified commit 4939274](https://github.com/ProgramComputer/open-math-research/commit/493927403026506d4bea4045f629da214ae51a24). The ZIP downloaded from the public record matched the rebuilt archive byte for byte.

The ZIP contains the seven topic Lean modules, with no additional local Lean dependencies. The ISC license is in its ZIP comment. The archive SHA-256 is `1466aa612cd1eb34d00b1dbb125c0dc6b1434c0fe2cbd159ce560fe9cbb8472c`. The sources matched the reviewed copies byte for byte. In a fresh directory containing just the verification scripts and shared checker code, the extracted proof files rebuilt successfully and reproduced the exact exported file. The same verifier can be run by unpacking the seven files into `topics/lascoux/linear-transfer/lean/` alongside `verify.sh` in a fresh checkout of the verified commit.

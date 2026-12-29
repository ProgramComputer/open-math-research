# The ECT disproof for parallel jobs with overhead

The [separate claim](lean/EctClaim.lean) specifies the exact makespans for all positive integer scales and repetition counts. It also states a uniform refutation of [the prediction in the abstract](https://actapress.com/Abstract.aspx?paperId=31967). For every $n\ge12$ and every real additive constant, some repetition count beats $58/25>30/13$ on $25n$ processors. The comparison schedule is feasible. An optimal offline schedule can only decrease the benchmark cost.

- [EctModel](lean/EctModel.lean) uses nonnegative real starts and finite subsets of processor indices. Every previous allocation that overlaps in time must be disjoint on processors. Greedy choices minimize completion time against all such placements in input order.
- [Duration](lean/Duration.lean) and [Period](lean/Period.lean) prove capacity bounds, the unique optimal free width, and the barrier against later insertions.
- [Online](lean/Online.lean) constructs an ECT schedule and proves the time formula for every ECT schedule, including all ties. [Offline](lean/Offline.lean) assigns the triples by remainder and quotient. [Resolution](lean/Resolution.lean) takes enough repetitions to defeat any additive term.

The limit-superior arithmetic, offline optimality and the interpretation for the availability-vector implementation appear in the [paper](paper.pdf#page=3). The direct disproof in Lean uses the stronger finite separation with an arbitrary additive constant. Local development fixed type coercions and a module import. These were build errors. No mathematical hypothesis changed.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/ect-overhead.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/ect-overhead"
USE_MATHLIB_CACHE=1 bash topics/ect-overhead/lean/verify.sh "$out"
cmp topics/ect-overhead/statement.txt "$out/statement.log"
cmp topics/ect-overhead/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS ECT.resolution : ECT.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52466951118) at [0e6a8b74](https://github.com/ProgramComputer/open-math-research/commit/0e6a8b7489c72b77d6c04048b9fa90ba02f27dc7) built all 7 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 28,538,013 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 9,318 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'ECT.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 9,318 declarations with no errors. Lean4Lean accepted the same export and reported 8,519 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52467526268) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52467841264) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 60287754](https://github.com/ProgramComputer/open-math-research/commit/60287754c4e5ce199e900d1339894f8b76c5140f).

[Zenodo DOI 10.5281/zenodo.25743395](https://doi.org/10.5281/zenodo.25743395) archives the 7 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `4b8eb9ff08ddc316dcb3c1e1820fdb30f0a8ee489e815e267be9698c5b1f0123`. Use the pinned tools and commands above at that commit to rebuild the proof.

# Verification of the joint repair

**🟩 Full · Lean 4.37.1, 24 December 2026.** [Theorem 2](paper.pdf#page=2) and its [numerical consequence](paper.pdf#page=1) are checked together in [TuzaJoint.verifiedRepair](lean/VerifiedRepair.lean). The unrestricted factor-two conjecture remains open.

The [Zenodo proof archive, DOI 10.5281/zenodo.25597989](https://doi.org/10.5281/zenodo.25597989), contains all 23 local Lean sources from [verified commit e2dfb6b935d3](https://github.com/ProgramComputer/open-math-research/tree/e2dfb6b935d3f51e494dc0e53f44b7b84879e993/topics/tuza/joint-repair). The public ZIP matched the checked sources byte for byte. Its SHA-256 is 1d038791058bea864ff3fac01c6ae0183a8b58d6b86781809ef9b7999f3812bc. The [Linux replay](https://github.com/ProgramComputer/open-math-research/actions/runs/51568063088) and local macOS build gave identical export hashes.

## Scope of the export

The exported theorem has the type [TuzaJoint.Claim](lean/Claim.lean), the conjunction of two propositions specified separately from the implementation.

* [StageStatement](lean/StageStatement.lean) states the two purchases at a score-maximizing optimal triple and any greedy grouping. It requires two sets of graph edges, the two upper bounds, the nonlink condition on every survivor of the first stage and coverage by the union. Clearing the first subtraction gives $2J+4C=2S-6J$ in the paper’s notation. In the second budget, natural subtraction implements the positive part of $T-\sigma$. The retained family has size at most $\alpha$ and at least $T-\sigma$, so the outer subtraction is exact.
* [Intended](lean/TriangleStatement.lean) uses adjacency and explicitly lists the three edges of a triangle. It quantifies over all finite vertex types and simple graphs. No packing or cover data are assumed. The no-shared-pair condition gives edge disjointness. The same file proves equivalence with the maximum and minimum definitions, in both directions.

The [switch construction](lean/TuzaSwitchCover.lean) and [joint purchase](lean/JointCover.lean) give the first set. [Witness](lean/Witness.lean) constructs the second using the three-partite repair lemma. [UniformRepair](lean/UniformRepair.lean) discharges the hypotheses of the [integer certificate](lean/Balance.lean) for one and the same configuration. [ExactClaim](lean/ExactClaim.lean) converts the numerical theorem back to vertex triples.

## Reproduce the build

Use a fresh directory on Linux or macOS, Bash, Python 3.10 or later, Git, tar, a C toolchain, sha256sum, internet access and the [official Lean 4.37.1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with its bundled checkers on PATH. Start in the repository root. The build directory named below must not exist yet.

```sh
bash topics/tuza/joint-repair/lean/check.sh "$PWD/build-tuza-repair"
```

The script downloads the pinned upstream source, applies [compatibility edits](lean/compat.py) in the build directory and verifies the resulting digest. It uses the [shared release setup](../../../shared/lean/release-4.37.1/environment.sh) to build the mathlib imports and verify the dependency revisions. Set MATHLIB_SRC and TUZA_SRC to absolute paths of existing clean dependency checkouts to reuse them. The upstream repository needs the named commit in its object store. The script reads that exact commit with git archive.

Expect 131 built modules, including 23 local modules, 32 axiom reports, a JSON statement comparison and a final PASS line for both kernels. The local modules compile with warnings treated as errors. A fresh proof directory is required on each run. A different path or platform can change the export bytes. The statement, axiom set and acceptance by both kernels are the checks to compare.

## Executed audit

The local build ran on arm64 macOS with the pinned source checkouts. The root command was the one above with a fresh temporary destination. The following commands describe its final steps, from the build directory with LEAN_PATH set by the script and SHARED pointing to the [release checks](../../../shared/lean/release-4.37.1).

```sh
leanexport VerifiedRepair -- TuzaJoint.verifiedRepair >proof.ndjson
python3 -I "$SHARED/check.py" proof.ndjson TuzaJoint.verifiedRepair TuzaJoint.Claim
leanchecker --from-export proof.ndjson
nanoda_bin "$SHARED/nanoda.json" <proof.ndjson
```

| Check | Result |
|---|---|
| Lean | 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36, latest stable when checked |
| mathlib | [58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) |
| Graph dependency | [AaKanrui, dafa2cb67fde0e1308f706c8b42c87e2c7840f61](https://github.com/AaKanrui/math/tree/dafa2cb67fde0e1308f706c8b42c87e2c7840f61/Tuza), 108 dependency modules built from source |
| Dependency adaptation | SHA-256 f6b47de4faa84aa7f5b82c831c3e0f4a88b612f724aedf94da13e5cff76d3c77 over paths and individual file digests |
| Source audits | All 32 reports used only propext, Classical.choice and Quot.sound |
| [Export and comparison](export.json) | Lean4export 3.1.0, format 3.1.0. All 16,672 declarations reachable. Exact type matched, same three axioms |
| Official kernel | Lean default kernel accepts the solution |
| Independent kernel | Bundled Rust Nanoda 8de7e0c4ed3052745a7f8725164efd9e76d84c56 checked 16,672 declarations with no errors |
| Export SHA-256 | dcfc4093976aa728e1ece35bcd8f271331475e8a46ec977ed4219684dd383f53 |

An earlier local export of the numerical assertion alone contained 16,666 declarations. It passed both kernels. The final export above adds the two witnesses and supersedes that audit. Initial porting failures concerned renamed identifiers, tactics and elaboration. They were resolved before the successful clean build. No result here relies on an unchecked custom axiom or on the reported numerical bound from the book-exchange manuscript.

## Review and credits

The [independent agent-assisted review](review.md) covers both the written proof and the scope of the additional witness statement. The reviewer inspected source and statements. The builds and kernel replays above are separate verification steps. ProgramComputer used OpenAI Codex in developing and verifying the result. The graph definitions and prior estimates are due to the upstream authors credited in [the sources](sources.md).

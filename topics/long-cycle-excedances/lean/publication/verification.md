# Long-cycle excedance interlacing verification

[Original statement](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/0561796d967ec01ab739a53449a759a18103a3f9/tex-source/realRootedOpenProblems.tex#L37-L51) · [Current theorem entry](https://www.symmetricfunctions.com/realRootedWords.htm#conjLongCycleExcedances) · [Checked theorem](sources/OriginalLongCycleExcedance.lean) · [Separate specification](sources/AuditLongCycleAll.lean) · [Source inventory](sources/modules.json)

The 9,613 proof modules from the [research build](https://github.com/ProgramComputer/open-math-research/actions/runs/47163587331) were ported to Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The independent statement module brings the total to 9,614. Every module is in the import closure of `AuditLongCycleAll`. The [stable build](https://github.com/ProgramComputer/open-math-research/actions/runs/47249356419) used checkout `f054d8bba139ddb770169ebbe22b5d6fc5649b7e`. It restored earlier successful modules only when their source digests, transitive import keys and compiled object digests matched. It required all imports before accepting a module. The separately packaged sources allow a fresh build without these checkpoints.

| Declaration | Lean check | Axioms |
|---|---|---|
| [RepositoryQuotientAudit.original_long_cycle_excedance_conjecture](sources/OriginalLongCycleExcedance.lean) | Proved from the permutation enumerators | `propext`, `Classical.choice`, `Quot.sound` |
| [AuditLongCycleAll.comparison](sources/AuditLongCycleAll.lean) | Equality of the two propositions by reflexivity | `propext`, `Classical.choice`, `Quot.sound` |
| [AuditLongCycleAll.original](sources/AuditLongCycleAll.lean) | Proof at the separately specified type | `propext`, `Classical.choice`, `Quot.sound` |

The port changed mathlib API calls, tactic arguments and resource settings. An equality of real numbers is now proved before substituting the large rounding tables. A successor-size lemma substitutes the identified size before applying the original phase-window theorem. This avoids expanding the whole polynomial during unification. [All 10,176 finite pairs](https://github.com/ProgramComputer/open-math-research/actions/runs/47246825221) and the [739-module fixed-cutoff group](https://github.com/ProgramComputer/open-math-research/actions/runs/47189833652) passed. The first comparison attempt rejected an inferred coercion in the separate specification. [Correction and independent review](statement-review.md#correction-and-independent-recheck)

## Export and kernel replay

The [export and axiom audit](https://github.com/ProgramComputer/open-math-research/actions/runs/47249356419/job/144760873608) passed. The export contains 572,831 declarations and 38,291,497 expressions. The audit followed the dependencies of all three roots and found no extra declaration groups. The source manifest SHA-256 is `e492e01ce4fb4c96e05efcac137138264bdf6cf0a67615969e0ebc41bcb78a0e`. The export SHA-256 is `55aee3352a8f8d61ac21ea9904a9485731b4bb7cd7fdec65a3be7a980ab774de`. [Export summary](summary.json) · [Definitions and axiom report](axioms.log) · [Tool hashes](toolchain.txt)

**Independent replay passed.** All 572,831 declarations were checked exactly once in the accepted set of 39 successful jobs. Every worker parsed the same complete export and rejected skipped declarations. The [Rust driver](nanoda-lanes.rs) assigns declaration indices to [Nanoda 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) at commit `4c544ed4099c8227f07d5de77ad1e69fb0740a27`, built with Cargo 1.100.1 and rustc 1.100.1 using the locked dependencies. Each job records an index only after the kernel returns from checking that declaration. The driver preserves the original environment, dependency order and declaration cutoffs. [Scheduler review](lanes-review.md)

The unmodified library checked 572,827 declarations. For four closed rational computations in Bowen Zuo’s cutoff-five and cutoff-six proofs, the [opacity patch](opaque-theorems.patch) disables unfolding earlier theorem bodies. It changes neither the proof terms nor the theorem-body check. The type checker still validates the statement, infers the type of the proof and compares it with the statement. A diagnostic trace showed repeated expansion of the proof of `Nat.eq_or_lt_of_le`. All four original bodies passed [individually](https://github.com/ProgramComputer/open-math-research/actions/runs/47282534560) and [together](https://github.com/ProgramComputer/open-math-research/actions/runs/47282692144/job/144871870951). Only the combined job counts toward coverage. [Independent source review of the patch](opacity-review.md)

The [worker inventory](coverage/workers.json) identifies the run, job, checkout, executable, artifact and hashes for each successful check. The [coverage verifier](verify-coverage.py) checks the archived receipts, kernel options, exact index lists and disjoint union. An [independent scan](check-order.py) of the export reconstructed the order digest `e06b6c49dafa4e77722485ec1726bbd4dad90688d6f126caa3ad4355ec618d08` and placed the two exponential and two rounding proofs at indices 60416, 60423, 61082 and 61089. Receipts document the run. A fresh proof check requires replaying the export.

Earlier attempts with a missing manifest, a stack overflow or disconnected runners supply no coverage. Superseded workers were cancelled. The separate single-process trials of the bundled checkers are excluded from the independent result. The successful replay used the Rust library and the scheduling and opacity changes described above.

## Rebuilding from the published sources

The package includes the six entry and comparison files as readable Lean source. Three tar archives contain the remaining Lean files. The modules manifest gives the SHA-256 digest of every source in the exact transitive import closure of `AuditLongCycleAll`. The build needs no research-branch checkout, expiring CI artifacts, external certificate downloads or precompiled repository objects.

On Linux, install elan, Python 3.11 or later, Git, Bash, GNU time, coreutils and Rust 1.100.1 with Cargo. Allow space for the pinned toolchain, the mathlib cache, proof objects and the uncompressed export. A full sequential rebuild is expensive. Use a fresh directory and adjust the number of parallel compiler processes to the host's memory. From the repository root run

```sh
set -eu
ulimit -Sn 65536
export LEAN_NUM_THREADS=1
src="$PWD/topics/long-cycle-excedances/lean/publication"
work=$(mktemp -d)
python3 -B "$src/rebuild.py" prepare "$src/sources" "$work/build"
(
  cd "$work/build"
  lake exe cache get
  lake env python3 -B "$src/rebuild.py" build "$src/sources" "$work/build" --jobs 2
)
bash "$src/verify-full.sh" "$work/build" "$work/evidence" export-only
python3 -I "$src/reproduce.py" "$work/evidence"
```

To check just the archived receipts, run `python3 -I topics/long-cycle-excedances/lean/publication/verify-coverage.py topics/long-cycle-excedances/lean/publication/coverage` from the repository root. The full command above instead regenerates the export, verifies its digest and declaration order, and repeats each job serially in a fresh directory. Different thread counts do not affect the sorted indices.

The build checks the Lean and mathlib revisions, verifies every source digest and compiles the modules in import order. The replay script prints both definitions, checks the axiom lists and exports the three theorem roots and their dependencies. The independently specified claim quantifies over the lower size, so its two sums use sizes $n$ and $n+1$. The equality proof is by reflexivity after unfolding. The proof at the separate type is also included in the export. [Statement comparison](statement-review.md)

## Archived Lean proof sources

[DOI 10.5281/zenodo.24817517](https://doi.org/10.5281/zenodo.24817517) archives the 9,614 Lean sources from [verified commit c6eb086b](https://github.com/ProgramComputer/open-math-research/commit/c6eb086b48d6168d921e34cfc6c6733b77525bb8). The ZIP SHA-256 is `95ecb7af2382063b1004487d38f345ccc860ccb57b006eb133a6232cd072c5e7`. Every module matches [the checked inventory](sources/modules.json). The archive credits ProgramComputer and Bowen Zuo.

## Credits and license

ProgramComputer supplied the assembly and the all-size argument for cutoffs at least eight in this formal proof. The fixed-cutoff sources credited to Bowen Zuo come from [v1.2.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554) for cutoffs three through six and [v1.3.0](https://github.com/AlexZander-666/long-cycle-excedance-interlacing/tree/84418bbac7f071f49394c9dc297501671e1a2052) for cutoff seven. ProgramComputer adapted these sources to the common toolchain. Zuo's Lean software retains its [Apache 2.0 license](LICENSE-Apache-2.0) and [notice](NOTICE). The [upstream license scope](LICENSE-SCOPE.md) distinguishes software from separately distributed documents. The repository's original code is under the [ISC license](../../../../LICENSE). The Lean archive includes the notices at the end of the comparison module.

## Manuscript revision, 22 December 2026

The [revised article](../../paper.pdf#page=37) restores the missing TeX input for Section 17 and collects the range estimates and sign certificates in Appendices A through M. Section 18 uses ProgramComputer's arguments at three and from seven onward and Bowen Zuo's results for four through six. This written division of cases differs from the formal assembly recorded above. The formal sources, checked statement and archived version are unchanged. The November account that described the formal proof as open is superseded. [Reader review and build checks](../../manuscript-review.md)

# Verification of the unit-slack disproof

**🟩 Full · Lean 4.37.1** verifies [Theorem 1](paper.pdf#page=1). The [final theorem](lean/Resolution.lean) is `AdmissionClaim.resolution : AdmissionClaim.Claim`. The [joint statement](lean/Joint.lean) is the conjunction of two [independently specified propositions](lean/AdmissionClaim.lean). Their author worked from the paper without consulting this proof. The [statement comparison](comparison.md) checks the original model and derives the unit-slack formula from the source. Lean takes that specialization directly. It does not implement the formula for the other slack intervals.

* `LowerBound` quantifies over every deterministic policy, $m\ge576$, nonnegative ratio below $1151/575$ and real additive constant. The witness consists of a strictly ordered legal input and a feasible offline schedule with load above the supposed guarantee. This rules out even an unattained infimum of $2+1/m$.
* `UnitSlackRefutation` proves that no policy is competitive at $2+1/m$ for these machine counts. It includes the purely multiplicative case by taking the additive constant to be zero.

## From the definitions to the violation

1. [Start](lean/Start.lean) extracts one irrevocable decision per new release. [Count](lean/Count.lean) proves the machine capacity bound at a point just before a time and the existence of a slightly earlier point retaining enough occupancy.
2. [Arrival](lean/Arrival.lean) constructs one adaptive job. [Offline](lean/Offline.lean) schedules the initial jobs and fits pairs by center order. [TestWindow](lean/TestWindow.lean) combines the online and offline estimates. The formal estimate bounds the load lost per pair by six. A non-strict loss bound suffices.
3. [Charges](lean/Charges.lean) proves that every accepted initial job contributes to at least one of the seven counts. The proof needs only this direction of the partition identity.
4. [Frame](lean/Frame.lean) appends a test while reserving the gap for the initial jobs. [Weights](lean/Weights.lean) builds all six rows. Linear arithmetic derives the weighted inequality. [Resolution](lean/Resolution.lean) chooses the scale and extracts the violating witness by contradiction. The [Python calculation](check.py) is independent of Lean. The proof takes no certificate or externally computed row inequality as a hypothesis.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/commitment-slack.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/commitment-slack"
USE_MATHLIB_CACHE=1 bash topics/commitment-slack/lean/verify.sh "$out"
cmp topics/commitment-slack/statement.txt "$out/statement.log"
cmp topics/commitment-slack/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS AdmissionClaim.resolution : AdmissionClaim.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 31 December 2026 UTC the latest stable release was Lean 4.37.1. The [clean Ubuntu build](https://github.com/ProgramComputer/open-math-research/actions/runs/52988432892) at [1f9aaf75](https://github.com/ProgramComputer/open-math-research/commit/1f9aaf758da6d848d107a7c3e159b72ddb0f8b75) compiled all eleven modules with warnings treated as errors. The proof sources also compiled locally on macOS.

The [statement export](statement.txt) matched the first 26,977,183 bytes of the closed solution export exactly. The [audit](export.json) verified the theorem type and found all 8,983 declarations reachable. Its only axioms match the local and hosted Lean reports.

~~~text
'AdmissionClaim.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The default Lean kernel accepted the export. Nanoda checked 8,983 declarations with no errors. Lean4Lean accepted the same file and reported 8,192 declarations under its counting convention. See the [independent check of this evidence](ci-review.md).

## Review and manuscript

A [fresh blind reviewer](blind-review.md) read an anonymous manuscript and reconstructed the scheduling argument and arithmetic before inspecting the formalization. The reviewer checked both the statement and the proof sources. The final paper incorporates both exposition suggestions by deriving the weights from the seven constraints and explaining the leading coefficients before the finite losses. It also compares the simultaneous and general release guarantees in the subsequent Greedy BestFit paper. Neither change alters Theorem 1. The reviews were agent-assisted.

The coordinator reran the independent calculation, checked the source scope and inspected all four rendered pages. With Tectonic 0.17.0 the repository's clean build uses `SOURCE_DATE_EPOCH=1797897600` for reproducible PDF metadata. The [manuscript commands](README.md#reproduce-the-checks) compare the PDF byte for byte with the clean build and check the links and review record.

The SPAA DOI resolver redirected to ACM, which returned HTTP 403 to the automated link checker. I confirmed the title, authors, DOI and pages in Crossref and the statement in the author-hosted PDF. The manuscript links the printed DOI to its Crossref entry and links §1.1 directly to that PDF.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52989496865) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52989821901) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 56917916](https://github.com/ProgramComputer/open-math-research/commit/56917916a674ed4255b56bcf640f454bdc064c66).

[Zenodo DOI 10.5281/zenodo.25838769](https://doi.org/10.5281/zenodo.25838769) archives the 11 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `8b6fafba134022131c3a82a9684832a6bf6917b3429066120cd71af54b02ab1d`. Use the pinned tools and commands above at that commit to rebuild the proof.

An independent agent-assisted audit downloaded the public ZIP separately and checked all 11 modules against Git, including the import closure of `Resolution.lean`. The ZIP contains 29,335 bytes of Lean source and no other files. The coordinator checked the four commit-specific metadata links and confirmed in a browser that the DOI opens Zenodo version 1.0, credited to ProgramComputer.

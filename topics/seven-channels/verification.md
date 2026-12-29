# Verification of the seven-channel comparison

The [independent statement](lean/ChannelClaim.lean) specifies the nonpreemptive belief model from Sections 3 and 4.1 of [Hira et al.](https://doi.org/10.1017/S0269964826100382) and the expected average criterion on p. 5. The [solution](lean/Resolution.lean) derives the strict throughput comparison from those equations. Both policies start service on a channel, continue it on failure and use the next ranked beliefs after success. The proof is uniform over legal initial vectors, including any prior-completion history in Section 5.2. In particular a change in the first choice cannot affect the limiting comparison.

- [Sequence](lean/Sequence.lean) verifies the legal-state invariant, the greedy ranking, the alternative rule and the reset word.
- [Expectation](lean/Expectation.lean) and [Interpolation](lean/Interpolation.lean) clear the failure probability and reduce the identity to the Boolean vertices.
- [IntegerPrice](lean/IntegerPrice.lean), [Prices](lean/Prices.lean) and [SwapGain](lean/SwapGain.lean) check the exact equations, a uniform bound and the strict gain in the kernel. The Python checkers additionally bound the gain and greedy rate in narrow rational intervals.
- [ReturnTime](lean/ReturnTime.lean) constructs a bounded solution of the stopped equation by monotone convergence. [Average](lean/Average.lean) proves uniform convergence and the positive rate increase.

Lean works in the original belief recursion. The [paper](paper.pdf) explains its derivation from independent hidden channels and the equivalence of tie orders. No optimality claim about the alternative rule or lower bound on the number of channels is intended.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/seven-channels.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/seven-channels"
USE_MATHLIB_CACHE=1 bash topics/seven-channels/lean/verify.sh "$out"
cmp topics/seven-channels/statement.txt "$out/statement.log"
cmp topics/seven-channels/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Channels.resolution : Channels.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52456179329) at [db20fe94](https://github.com/ProgramComputer/open-math-research/commit/db20fe94e051d8d03c221850dda6380f376c101f) built all 10 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 26,973,445 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 13,740 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Channels.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 13,740 declarations with no errors. Lean4Lean accepted the same export and reported 12,727 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) judged an anonymized mathematical argument before inspecting the Lean source. The manuscript also received a readability review. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52456671883) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52456970018) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 2437357e](https://github.com/ProgramComputer/open-math-research/commit/2437357e381acece17275db51482a4a32a44fa00).

[Zenodo DOI 10.5281/zenodo.25740541](https://doi.org/10.5281/zenodo.25740541) archives the 10 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `fab9d2968bd7e30e978672a2324150c06364f15a31f469cb5351039cb49e620f`. Use the pinned tools and commands above at that commit to rebuild the proof.

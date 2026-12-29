# Verification of the Gaussian KG-index counterexample

## Statement comparison

The [specification](lean/KGClaim.lean) follows [Edwards, Fearnhead and Glazebrook, equations (4.7)–(4.10)](https://arxiv.org/pdf/1607.05970v2#page=12) and [Conjecture 18](https://arxiv.org/pdf/1607.05970v2#page=22). The centered observation is the sum of the centered latent Gaussian mean and independent standard Gaussian noise. Dividing it by $n+1$ gives the increment in the posterior mean. The value functions take the current mean minus the charge as input. This translates each zero-mean index by the current mean. The index predicate requires the actual least zero charge at every positive horizon and the limit of these minima.

[Bonus.resolution](lean/KGResolution.lean) proves [Bonus.Claim](lean/KGClaim.lean). At prior precisions one and two the mean gap is positive and lies strictly between the exact and approximate relative learning bonuses. The event in the statement uses the updated mean $Y/2$ of arm one. Its probability is positive. On that event the Gittins index of arm one strictly rises, yet the approximate index of arm two strictly exceeds that of arm one. No tie convention affects either choice.

1. [Gaussian identities](lean/KGCall.lean) check the update law and convolution. [Regularity](lean/KGRegular.lean) gives integrability and the limiting charge criterion.
2. [The dynamics](lean/KGDynamics.lean) bound the unrestricted index and give its existence. [The one-step threshold](lean/KGThreshold.lean) fixes the KGI bonuses.
3. [The sampling bound](lean/KGBlock.lean) commits after a fixed number of observations. [The tail estimate](lean/KGTail.lean) and [the comparison](lean/KGCompare.lean) use $256$ observations and an exact discount defined by a Gaussian integral.

The witness takes $z=64$. The proposition asserts existence, sufficient to disprove the conjecture. The particular observation interval and the theorem for every $z\ge64$ are written results. Neither relies on floating-point estimates.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/gaussian-kg.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/gaussian-kg"
USE_MATHLIB_CACHE=1 bash topics/gaussian-kg/lean/verify.sh "$out"
cmp topics/gaussian-kg/statement.txt "$out/statement.log"
cmp topics/gaussian-kg/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Bonus.resolution : Bonus.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52438941376) at [6e21b98e](https://github.com/ProgramComputer/open-math-research/commit/6e21b98ee0f49a7184f09c556216031047747e2c) built all 9 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 181,068,941 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 53,550 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Bonus.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 53,550 declarations with no errors. Lean4Lean accepted the same export and reported 51,487 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52440208023) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52441086137) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 32f0cc07](https://github.com/ProgramComputer/open-math-research/commit/32f0cc07c6ef70061b66145a319930462fa8bc13).

[Zenodo DOI 10.5281/zenodo.25737552](https://doi.org/10.5281/zenodo.25737552) archives the 9 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `9327c154fc8d50d05135c1d93c1468ae4a7222bd4000edde65bb9b5d4b1b9487`. Use the pinned tools and commands above at that commit to rebuild the proof.

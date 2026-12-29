# Verification of the turnpike theorem

[Turnpike.resolution](lean/Resolution.lean) proves [Turnpike.Claim](lean/TurnpikeClaim.lean). The target is the first conjecture of Borst, Bruno, Coffman and Phillips in [§4 of the author manuscript, p. 11](https://www.ee.columbia.edu/~egc/webpapers/Two-Atom.pdf#page=12).

## Coverage

The number of jobs at age zero is the fresh count. A job of age $i$ for $1\le i\le k$ has exactly $k+1-i$ units of work left. The multiset stores $k-i$ so an entry of zero means one remaining unit. The empty multiset means no known job. Multiplicity recovers every age count. A legal action splits this multiset into service and waiting and chooses the number of tests, filling as many machines as possible. The independent outcomes are averaged after the entire action is chosen.

The source asks for optimality of a decision. The theorem gives one admissible policy simultaneously optimal at every state, making that decision above the stated threshold. It allows ties. Its objective uses the maximum work horizon and the first conjunct proves that every longer horizon has the same cost for every admissible policy.

## Proof modules

1. [Dynamics](lean/Dynamics.lean) and [Expectation](lean/Expectation.lean) check work, multiset updates and independent draws. [Bellman](lean/Bellman.lean) selects minimizers over finite sets of legal actions.
2. [Underload](lean/Underload.lean) treats states in which every job fits. [Exchange](lean/Exchange.lean) compares a test taken early with serving one unit of a marked job. [Threshold](lean/Threshold.lean) replaces each selected old job in turn.
3. [Policies](lean/Policies.lean) proves horizon stability and optimality of a policy using the cutoff and the work bound. The final theorem supplies the cutoff proved in the previous step.

The formal claim covers $m>2$ and the uniform threshold of Theorem 1. The sharper state rule, the $k=1$ extension below the threshold, the sharpness construction and the table bound are written results. The two-machine case is credited to the original paper.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/turnpike-jobs.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/turnpike-jobs"
USE_MATHLIB_CACHE=1 bash topics/turnpike-jobs/lean/verify.sh "$out"
cmp topics/turnpike-jobs/statement.txt "$out/statement.log"
cmp topics/turnpike-jobs/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS Turnpike.resolution : Turnpike.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52448057060) at [5acb258f](https://github.com/ProgramComputer/open-math-research/commit/5acb258ff2832664989faf9f4827c351cc0b2a79) built all 9 Lean files with the locked dependencies. Draft builds exposed elaboration and linter errors. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 25,187,481 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 9,216 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'Turnpike.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 9,216 declarations with no errors. Lean4Lean accepted the same export and reported 8,423 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized manuscript before comparing the Lean source with the original claim. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52448856946) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52449132109) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit 8c313055](https://github.com/ProgramComputer/open-math-research/commit/8c31305575b3512c6d46210ea5d759af95038410).

[Zenodo DOI 10.5281/zenodo.25738792](https://doi.org/10.5281/zenodo.25738792) archives the 9 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `8daa66f695bc8903365e71547f7f4f94fd17dde4612359a41681fab93cd55efd`. Use the pinned tools and commands above at that commit to rebuild the proof.

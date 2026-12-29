# Verification of the Worst Fit ratio

[Conjecture 9, p. 11](https://math.haifa.ac.il/lea/seminar/lazybp.pdf#page=11) and [Conjecture 12, p. 14](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=14) are checked in the online, fixed-order model. The [specification](lean/PackingClaim.lean) defines moves on multisets of real loads and histories starting from empty bins. A move either opens a forced bin or adds to a fitting bin. The Worst Fit flag requires the latter choice to be a minimum. Equal minima give the identical multiset after an insertion. The comparator can choose any feasible bin. This captures arbitrary advance knowledge without allowing a permutation of the items.

The [upper bound](lean/Upper.lean) compares all outcomes, so applies to a maximizing comparator. A maximizing count exists because there is a legal placement at each step and the number of bins is bounded by the input length. The [lower bound](lean/Resolution.lean) gives, for every smaller coefficient and every real additive constant, a common list and two legal histories violating that estimate. The comparator need not be proved optimal on those histories. Its actual count suffices. [Block.lean](lean/Block.lean) checks the placements at $d=1/16$ in §5 of the paper.

## How the induction implements the proof

* [Loads](lean/Loads.lean) proves unit capacities, strict separation of pairs and volume conservation. [Scales](lean/Scales.lean) and [Budget](lean/Budget.lean) implement the credits from §3 of the manuscript.
* For each prefix, `State` maintains the count inequality and a budget at every scale. If $C=B+P$ is the multiset of comparison loads, only $B$ receives gradual credits. Bins in $P$ already count two. Writing $D_t(B)$ for the sum of $1-F_t(v)$ on $B$, the condition is $2\thinspace \mathrm{card}(C)\le W_t+D_t(B)$, where $W_t$ is the total Worst Fit credit. Only active loads participate in the exception test.
* [LastOpening](lean/LastOpening.lean) proves the count at an opening from the previous budgets. For $1/3<x\le1/2$, use a scale strictly above $1-x$ and below all old comparison loads. A Worst Fit bin accepting this item had credit strictly below two. For larger $x$, choose a scale near one half so total comparison deficit is at most one. A receiving bin would be light and could have no exceptional comparison load. For $x\le1/3$, [Volume](lean/Volume.lean) uses the old volume directly.
* [Opening](lean/Opening.lean) and [Both](lean/Both.lean) restore the budgets. [Changes](lean/Changes.lean) and [NonOpening](lean/NonOpening.lean) handle comparison insertions. When all old Worst Fit loads exceed the scale, the existing count inequality suffices to retire all old comparison bins if needed. This is the formal version of the separation in Lemma 2.

The Lean claim concerns both competitive ratios of Worst Fit on the original problem. The stronger skip variant and the full one-parameter family in the paper are written arguments. The first hosted attempt built the modules but could not check the axiom log because the source omitted the print command. Adding `#print axioms WorstFit.resolution` enabled the audit without changing the proof.

## Clean build and kernel replay

Use Linux x86-64 with Bash, Git, Python 3.10 or later, elan, sha256sum and network access. The [workflow](../../.github/workflows/worst-fit.yml) gives the exact release archive and checksum. Run these commands at the repository root.

~~~sh
out="$(mktemp -d)/worst-fit"
USE_MATHLIB_CACHE=1 bash topics/worst-fit/lean/verify.sh "$out"
cmp topics/worst-fit/statement.txt "$out/statement.log"
cmp topics/worst-fit/export.json "$out/summary.json"
~~~

The [driver](lean/verify.sh) treats Lean warnings as errors. It exports the statement before building the proof. It runs leanchecker, the [type and axiom audit](../../shared/lean/release-4.37.1/check.py), Nanoda with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json), and Lean4Lean. Expect “PASS WorstFit.resolution : WorstFit.Claim, Lean, Nanoda and Lean4Lean.” Both comparisons should exit silently with status zero.

## Versions and outcome

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

On 29 December 2026 UTC, Lean 4.37.1 was the latest stable release. The [clean Ubuntu run](https://github.com/ProgramComputer/open-math-research/actions/runs/52497244456) at [2d66494b](https://github.com/ProgramComputer/open-math-research/commit/2d66494b8b38f6912000823719a6f24952a5c856) built all 13 Lean files with the locked dependencies. The final build passed with warnings treated as errors.

The [separate statement export](statement.txt) matched the first 27,023,606 bytes of the solution export exactly. The [dependency audit](export.json) checked the theorem type and found all 8,718 declarations reachable. Lean reported the same axioms as the export audit.

~~~text
'WorstFit.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Lean's kernel accepted the export. Nanoda checked 8,718 declarations with no errors. Lean4Lean accepted the same export and reported 7,965 declarations under its counting convention.

## Review and reproduction

A fresh [blind reviewer](blind-review.md) read the anonymized argument before comparing the Lean source with the original claim and also assessed the manuscript. This was agent-assisted review. The coordinator separately checked the build logs, statement comparison, scope and rendered PDF. The research and publication workflows compare the regenerated export audit and statement digest with the two reference files.

## Publication and proof archive

The [research run](https://github.com/ProgramComputer/open-math-research/actions/runs/52497962445) and [publication run](https://github.com/ProgramComputer/open-math-research/actions/runs/52498367808) reproduced the statement export, proof digest, dependency audit and all three kernel outcomes. The released sources correspond to [commit eebaab3f](https://github.com/ProgramComputer/open-math-research/commit/eebaab3f7ae45856203e937a6fdcc51769f4c25c).

[Zenodo DOI 10.5281/zenodo.25749558](https://doi.org/10.5281/zenodo.25749558) archives the 13 Lean modules. The downloaded public ZIP contained exactly the local proof dependencies including the top theorem. Each file matched the published commit byte for byte. The archive SHA-256 is `ccf3626e8ab00aef754d5c268855e4296f176087d70b9df131d1b07ae8ee8b15`. Use the pinned tools and commands above at that commit to rebuild the proof.

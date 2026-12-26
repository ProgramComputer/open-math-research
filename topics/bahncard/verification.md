# Verification of the Bahncard bisection theorem

## Claims and definitions

The target is the unnumbered conjecture on [p. 247 of Himmelreich, Christianson and Wierman](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=9), below Figure 1. The single exported theorem [`Card.decision`](lean/BResolution.lean) has the separately written type [`Card.DecisionClaim`](lean/BDecision.lean). The specification uses four modules, each importing only earlier specifications or mathlib.

1. [`BQuestion`](lean/BQuestion.lean) defines the parameters, strategy, bill CDF, cost, optimality, differential system and exact search. [Pages 242–243](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d67d0c7-cb09-4eb6-921c-3e53d88f9379/content#page=4) allow mass at infinity. The CDF can therefore tend to a value below one. `Meets` quantifies over all positive durations. The offline bill is positive, so these inequalities give exactly a bound on the supremum. `Best` requires attainment and comparison with every feasible ratio of every law.
2. [`BEulerClaim`](lean/BEulerClaim.lean) adds the two fixed-step recursions at $p=1$. `GridAt` classifies strict failures on the unrolled grid. Its sign at the switch gives the same decision even if an earlier iterate already exceeds one. `GridClaim` quantifies over every positive integer step denominator, including 100.
3. [`BPaper`](lean/BPaper.lean) gives the generalized inverse and integrated quantile of Definition 2.1, equation (1). [`quantile_eq`](lean/BQuantile.lean) proves equality with the cost used by `Meets` for every policy and input. The [complementary-area argument](lean/BInverse.lean) permits jumps in the bill CDF. The integrals use [lower sums](lean/BArea.lean) of bounded monotone functions on compact intervals.
4. [`BDecision`](lean/BDecision.lean) adds uniqueness of the admissible parameter for all global CDF solutions and [the two strict failures](lean/BFailure.lean) on any continuous right continuation of a rejected trial. These are additional conjuncts beyond [`Card.paper_resolution`](lean/BResolution.lean). The proof of [`valid_end`](lean/BAdmissible.lean) extracts a trial from an arbitrary global law.

## Scope of the checked proof

The substitutions are $b=\beta$, $p=1-\delta$, $t=(1-b)T/C$ and $\alpha=1+(1-b)\lambda$. The piecewise equations use right derivatives. At the early threshold and at time one, the source's equality convention gives the incoming branch. See [Section 6](paper.pdf#page=7) for the two sides. A `Shot` has to satisfy the equations only before the first hit of one or first nonpositive outgoing rate. A zero signal returns the midpoint. Waiting only for a strict failure could stall at the optimum.

[Exact bisection](lean/BSearch.lean) proves existence of such trials for every interior parameter, classifies **all** trials and proves geometric bracketing for every permitted choice of signals. The certificate includes a law solving the equations at every nonnegative time, [equal cost](lean/BSteady.lean) and [optimality](lean/BLower.lean) over the full policy class. [Grid bisection](lean/BGrid.lean) proves strict opposite errors by [integral estimates](lean/BTrap.lean) at zero risk aversion. No transcendental evaluation is required.

The proof works directly with distributions. The interpretation as a threshold sampled from a uniform level, existence of local continuations into invalid values after rejection, and the specific tie and tie-free arithmetic examples are in the [paper](paper.pdf). The formal boundary algorithm stops at rejection. It has no need to construct an invalid continuation. No convergence claim is made about the notebook's different numerical residual or joint refinement at positive risk aversion.

## Clean build and kernel replay

Use a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../.github/workflows/bahncard.yml) also checks the stable release download against a pinned digest.

1. Start at the repository root. Choose a new output path and run the [verification driver](lean/verify.sh). It uses the [shared release environment](../../shared/lean/release-4.37.1/environment.sh) and treats warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/bahncard/lean/verify.sh "$out"
```

Expect `PASS Card.decision : Card.DecisionClaim, Lean, Nanoda and Lean4Lean.` The driver compiles the four specification modules and exports the statement before compiling the other 29 modules. It compares the exact prefix, checks the type, axioms and reachable declarations with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

```sh
cmp topics/bahncard/statement.txt "$out/statement.log"
cmp topics/bahncard/export.json "$out/summary.json"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The local macOS arm64 build used cached dependencies at these pins. The [independent specification](statement.txt) matched the first 32,700,096 bytes of the joint export. The [solution audit](export.json) confirmed the exact type, all 9,352 declarations reachable, and only `propext`, `Classical.choice` and `Quot.sound`. Lean's default kernel accepted the solution. The independent Rust kernel Nanoda checked 9,352 declarations with no errors. Lean4Lean reported 8,527 checked declarations. A clean build in a second directory reproduced both exports byte for byte.

## Independent review

The [argument review](argument-review.md) identified a false upper bound on when a trial would reach one. Proposition 7 now bounds the time for the sign decision. The [scope review](scope-review.md) checked the branch conventions and proved the two-sided comparison for every integer denominator directly. The two earlier reports precede the formal quantile identity. Their references to draft versions identify working files by digest.

A [fresh blind review](blind-review.md) compared the source and the anonymous manuscript, including exposition, with the original 29-module proof of `Card.paper_resolution`. Theorem 2 now specifies the return on equality, and the roadmap explains why only a minimizing split gives an equality. We retained the earlier theorem and added the four modules `BDecision`, `BTilt`, `BFailure` and `BAdmissible` so that the joint export also covers the strict failures for continuations and global parameter uniqueness. The [blind follow-up](blind-addendum.md) checked the revised wording and the expanded 33-module proof against the original question. All reviews were agent-assisted.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25653462](https://doi.org/10.5281/zenodo.25653462) contains all 33 checked Lean files from [commit bcfd285](https://github.com/ProgramComputer/open-math-research/commit/bcfd285c265f063c0709dcc6343a4f2606920127). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51930174191) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51930503724) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `d2596451c1e93b11b2c8008cc7ed680e06fe61746a44856c6ffdf7f666dbbfa0`. The [independent archive review](archive-review.md) matched all 33 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 33 Lean files with the sources in `topics/bahncard/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

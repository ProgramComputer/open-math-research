# Verification of optimal online peak control with recharging

**26 December 2026 UTC.** [Theorem 1](paper.pdf#page=3) answers the [on-peak replenishment questions](literature.md) for the model of Section 2. The public claim is the joint theorem [`Recharge.guarantees`](lean/RResolution.lean) of type [`Recharge.Guarantees`](lean/RClaims.lean). This specification imports three statement modules and no project proofs.

## From the original decisions to the theorem

1. [`RQuestion`](lean/RQuestion.lean) defines a positive horizon, bounds, battery, both objectives, offline infimum and online causality. Paths are indexed from zero. Data after the first $T$ coordinates are immaterial. `Feasible` quantifies over a bounded state path starting full. Its existential witness suffices because the [clipped recurrence](lean/RBalance.lean) realizes any feasible purchases causally. `Possible` quantifies over all deterministic purchase functions satisfying prefix causality. `Chain` uses one such function on all the least completions of a single path. The last completion agrees with the path throughout the horizon.
2. [`RValue`](lean/RValue.lean) proves attainment and a formula for the offline optimum, using the [linear interval tests](lean/RCuts.lean). [`RPolicy`](lean/RPolicy.lean) proves the necessity and sufficiency of buying at the caps. [`RHorizon`](lean/RHorizon.lean) proves feasibility at $T$. [`RRatio`](lean/RRatio.lean) treats zero denominators explicitly. Division by zero in the auxiliary definition `factor` returns zero in Lean. The theorem `fraction_iff` checks that this convention cannot change an inequality at any admissible factor.
3. To prove [`OnlineOptimum`](lean/RQuestion.lean) we need one path that attains the largest necessary factor. [`RBox`](lean/RBox.lean) starts with box corners. [`RClip`](lean/RClip.lean) divides a cell by an affine inequality, keeping passing points and adding crossings. The lemma `multiplier` proves these points test **every** affine inequality on the clipped cell. [`RSplit`](lean/RSplit.lean) and [`RPieces`](lean/RPieces.lean) subdivide at the comparisons defining the offline values. [`RWitness`](lean/RWitness.lean) obtains a finite game and extracts the forcing path. Thus the formal proof permits redundant test points. It does not require a vertex enumeration oracle.
4. [`Sharp`](lean/RQuestion.lean) and [`PositiveBenchmarks`](lean/RClaims.lean) state the horizon lower bounds. The [exact examples](lean/RSharp.lean) and [positive perturbation](lean/RSharpPositive.lean) work directly against arbitrary causal policies. [`RationalOptimum`](lean/RRational.lean) specifies rationality of the optimal factor, witness and purchases after rational prefixes. The proof uses [arithmetic closure](lean/RField.lean) and [rationality through the subdivision](lean/RExact.lean).
5. [`RandomComparison`](lean/RRandom.lean) quantifies over arbitrary outcome types for each input with a normalized positive linear mean on a space of integrable functions. Mean purchases must coincide on common prefixes. The [formal proof](lean/RMean.lean) chooses affine debit branches active at the means and averages their interval tests. It needs no integrability assumption on state witnesses. This proves the comparison for the whole box and each chain.

For ordinary probability, use the law of the finite purchase vector on each fixed input. A finite expected peak bounds the expectation of each nonnegative purchase. Feasibility is a closed condition on that vector by the interval tests. Restrict the law to this full-measure set and extend each vector beyond the horizon by zero. Ordinary expectation satisfies the stated mean laws, and causal random purchases have consistent prefix means. This interpretation is a modeling argument on paper. The theorem does not formalize measure theory or an adaptive adversary observing random outcomes.

The proof of the exact optimal guarantee and the rational witness is end to end. The optional trimming of wasted purchases, the specific vertex enumeration and program counts in Section 5, and the [worked three-slot example](demo/README.md) are separate written arguments. The [Python checker](demo/exact.py) uses exact rational arithmetic for the example.

## Clean build and kernel replay

Use a fresh checkout on Linux with Bash, Git, Python 3, `sha256sum`, elan and network access. The [Ubuntu workflow](../../.github/workflows/online-recharging.yml) also checks the stable release download against a pinned digest.

1. Start at the repository root. Choose a new output path and run the [verification driver](lean/verify.sh). It uses the [shared release environment](../../shared/lean/release-4.37.1/environment.sh) and treats warnings as errors.

```sh
out="$(mktemp -d)/check"
USE_MATHLIB_CACHE=1 bash topics/online-recharging/lean/verify.sh "$out"
```

Expect `PASS Recharge.guarantees : Recharge.Guarantees, Lean, Nanoda and Lean4Lean.` The driver compiles the four specification modules and exports the statement before compiling the other twenty modules. It compares the exact prefix, checks the type, axioms and reachable declarations with the [export auditor](../../shared/lean/release-4.37.1/check.py), and runs `leanchecker --from-export`, `nanoda_bin` with [restricted settings](../../shared/lean/release-4.37.1/nanoda.json) and `lean4lean --import`.

2. Compare the statement and solution records. Both commands should exit silently with status zero.

```sh
cmp topics/online-recharging/statement.txt "$out/statement.log"
cmp topics/online-recharging/export.json "$out/summary.json"
```

## Pins and results

| Dependency | Revision |
|---|---|
| [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with lean4export 3.1.0 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| [mathlib and lockfile](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) | `8de7e0c4ed3052745a7f8725164efd9e76d84c56` |
| [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `456abe5015fc8f54ea595561fc39523d7733c93f` |

The local macOS arm64 build used cached dependencies at these pins. The [independent specification](statement.txt) matched the first 32,684,678 bytes of the joint export. The [solution audit](export.json) confirmed the exact type, all 9,887 declarations reachable, and only `propext`, `Classical.choice` and `Quot.sound`. Lean's default kernel accepted the solution. The independent Rust kernel Nanoda checked 9,887 declarations with no errors. Lean4Lean reported 9,033 checked declarations. A clean build in a second directory reproduced both exports byte for byte.

## Independent review

The [first mathematical review](independent.md) examined the argument independently before the reviewer developed the two sharpness modules and the mean comparison. The [blind review](blind-review.md) assesses the manuscript and the formal scope separately. Both reviews were agent-assisted.

## Proof archive

[Zenodo DOI 10.5281/zenodo.25651586](https://doi.org/10.5281/zenodo.25651586) contains all 24 checked Lean files from [commit 72a2da9](https://github.com/ProgramComputer/open-math-research/commit/72a2da98b2fa574b9d562261b22ea0b25c172ee9). The [research check](https://github.com/ProgramComputer/open-math-research/actions/runs/51921548307) and [publication check](https://github.com/ProgramComputer/open-math-research/actions/runs/51921867485) both reproduced the statement and proof hashes, axiom list and three kernel verdicts.

The public ZIP has SHA-256 `c7d796e8b7e7c4921fa455b42d0a46eec636153a325072d3a5ae8454abd9fa28`. The [independent archive review](archive-review.md) matched all 24 source files to the verified commit byte for byte. To check the archive, use the linked commit and the prerequisites above. Extract the ZIP into an empty directory, compare the 24 Lean files with the sources in `topics/online-recharging/lean/`, and follow [the clean build steps](#clean-build-and-kernel-replay) with a fresh output directory. The checkout supplies the build driver and pinned dependencies.

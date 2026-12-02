# Weighted cycles verification

At proof commit `0c2b339`, Lean 4.33.1 checked both inequalities in `OpenMathResearch.WeightedCycles.weighted_count_sandwich`. The count is the cardinality of the type of permutations whose every cycle meets the weight threshold. The theorem uses the sum of the weights clipped at that threshold. Its hypotheses require nonnegative weights, a positive threshold and sufficient total weight. Multiplying the probability statement by $p!$ gives exactly the count statement, since $p! = p(p-1)!$ for a nonempty set.

The native compiler used release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Its pinned Lake manifest has SHA-256 `baa9bca94f285968d119941f92d946a2b4be4a212e342e8d599f401f42f90ac6`. Each new module compiled with `-DwarningAsError=true`. The terminal axiom report lists `propext`, `Classical.choice` and `Quot.sound`. At the same inputs the bundled `leanchecker WeightedCycleBounds` exited successfully. An independent-kernel replay of an export is pending.

A clean rebuild from an empty output directory checked all eight repository sources, five bundled kernel replays and four declarations. The log SHA-256 was `8049312fbad6798fd9a651d0229ae44618f88603fec773da0c394d3e439709da`.

At `ce14d56b4e40a22b21bf18e42a824676f180c126`, the native compiler also checked the separate terminal theorem `RepositoryQuotientAudit.original_weighted_coefficient_ratio` against the original permutation enumerators. It passed the standard-three-axiom audit, and `leanchecker --verbose WeightedOriginalRatios` exited successfully. The two word-averaging modules were separately rebuilt and replayed. This establishes the factor-five ratio for every numerator rank and each denominator rank in the stated range. The first hosted run stopped in the Python axiom-report parser when it encountered two Lean namespaces in a single audited source. The word-fiber identities now occupy their own module, allowing the driver to audit each namespace separately. [Initial run](https://github.com/ProgramComputer/open-math-research/actions/runs/46929866949)

The repaired hosted build at `cda04e6f18d4e61196b3849fdd5852bb120ff919` passed. All 26 repository source and staged-input hashes match the audited revision, all ten requested modules passed bundled kernel replay and all eleven named declarations passed the axiom audit. The report SHA-256 is `c4afdb161fc1e22d63a0111669f9e3687bf04f6382cc0e812d8d53f8ae545485`. An independent agent checked the word-fiber interpretation, transform error, positivity of the denominator, unrestricted numerator rank and the factor-five conclusion. [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46930563376) · [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46930563376/artifacts/15634522026) · [Independent mathematical review](https://github.com/ProgramComputer/open-math-research/pull/374#pullrequestreview-6155485337)

To reproduce the original coefficient proof from a full repository checkout with the pinned toolchain and Lake installed, run

```sh
python3 -Bu topics/long-cycle-excedances/weighted-cycle-bound/check-original.py "$(mktemp -d)/audit"
```

To rebuild the deterministic count proof on a prepared checkout of the pinned mathlib project, with its full Lake dependencies and compiled mathlib cache, run the following from the repository root. The output path must be fresh. The runner verifies the compiler, manifest SHA-256 and package revisions, then discovers the proof's dependencies from source imports.

```sh
python3 -Bu topics/long-cycle-excedances/weighted-cycle-bound/check-count.py \
  "$(mktemp -d)/audit" --mathlib-project /absolute/path/to/pinned-project
```

The exact enumeration can be repeated using Python's standard library. The comparison below requires the generated file to match every recorded row in order.

```sh
cd topics/long-cycle-excedances/weighted-cycle-bound
python3 check_weighted.py --cases /tmp/weighted-cycle-profiles.jsonl
gzip -dc checked-profiles.jsonl.gz | cmp - /tmp/weighted-cycle-profiles.jsonl
```

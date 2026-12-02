# Weighted cycles verification

At proof commit `0c2b339`, Lean 4.33.1 checked both inequalities in `OpenMathResearch.WeightedCycles.weighted_count_sandwich`. The count is the cardinality of the type of permutations whose every cycle meets the weight threshold. The theorem uses the sum of the weights clipped at that threshold. Its hypotheses require nonnegative weights, a positive threshold and sufficient total weight. Multiplying the probability statement by $p!$ gives exactly the count statement, since $p! = p(p-1)!$ for a nonempty set.

The native compiler used release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Its pinned Lake manifest has SHA-256 `baa9bca94f285968d119941f92d946a2b4be4a212e342e8d599f401f42f90ac6`. Each new module compiled with `-DwarningAsError=true`. The terminal axiom report lists `propext`, `Classical.choice` and `Quot.sound`. At the same inputs the bundled `leanchecker WeightedCycleBounds` exited successfully. An independent-kernel replay of an export is pending.

To rebuild on a prepared checkout of the pinned mathlib project, with its full Lake dependencies and compiled mathlib cache, run the following from the repository root. The output path must be fresh. The runner verifies the compiler, manifest SHA-256 and package revisions, then discovers the proof's dependencies from source imports.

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

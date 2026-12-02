# Verification of the finite consecutive-coefficient theorem

Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib `0df444a360eaa60ab8c11dca51a86af692955474` verified `RepositoryQuotientAudit.original_finite_relative_step` at repository commit `17f497f388b2cf870e4bc1b43d879dceb0d21912`. The [hosted build](https://github.com/ProgramComputer/open-math-research/actions/runs/46933161602) compiled 40 repository modules. All 40 committed source hashes and all 40 staged compiler-input hashes were compared with the downloaded report. The production script audited eight named declarations and replayed nine modules, then separately checked and replayed `CheckedEndpoints`. Its certificate `OpenMathResearch.FiniteIncrement.checkedEndpoints` uses no axioms. The final theorem reports only `propext`, `Classical.choice` and `Quot.sound`. All ten replay commands used Lean’s bundled `leanchecker`.

The quantified theorem uses the original strict-excedance enumerator at both sizes and divides its coefficient at rank $r$ by $r^n$ at size $n$. Every admissible denominator is strictly positive, as shown inside the proof. Its open lower and upper inequalities hold for all $251\le n\le999$ and $2\le k\le n$. The smaller upper bound requires both ranks to be central. [Formal statement](OriginalFiniteIncrements.lean) · [Mathematical bounds and proof](README.md)

Run the four checks from this directory.

```sh
python3 check.py
python3 check_full_grid.py /tmp/finite-increment-grids.jsonl
python3 check-lean.py --plan
python3 -Bu check-lean.py /tmp/finite-increment-lean-project
```

The integer endpoint checker reconstructed 84 blocks and the recorded bounds. The FLINT checker independently multiplied the linear factors at each size and checked all 5,877,144 size/rank/cutoff triples. The largest near-rank upper bound occurred at $(n,k,p,q)=(988,66,15,12)$, and the largest central upper bound occurred at $(988,90,11,11)$. Rounded upwards to nine decimal places they were $0.609802079$ and $0.485189020$. The full-grid output has one JSON record per size/rank pair. The local native build separately compiled the terminal statement with warnings as errors and replayed it with the bundled checker.

The archived workflow artifact is `finite-increment-grid-report`. The SHA-256 of its uncompressed log is `88493a93fe7cb8ffb63021cc2183043af9e0d024e52bbee6b887fdc5853bed68`.

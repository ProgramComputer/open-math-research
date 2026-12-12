# Cap-one matching theorem verification

The independently specified polynomial counts edge subsets of the standard two-row graph with no shared endpoints. The formal conclusion gives every zero, its multiplicity and its place between consecutive zeros in the next row. The comparison theorem proves equality with the singleton-piece enumerator by an explicit weight-preserving bijection. [Specification](lean/OneStatement.lean) · [Bijection](lean/OneMatching.lean) · [All-length proof](lean/OneSolution.lean)

The native research build used Lean 4.33.1 and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The audit of `OneLadder.original` reported `propext`, `Classical.choice` and `Quot.sound`. The publication target is Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The stable recheck and independent kernel result are pending.

From the repository root on Linux run the following commands with the shared publication tools. The final script tests that the exported theorem has the exact type of the separately supplied specification.

~~~sh
bash topics/ladder-one/lean/prepare.sh
(cd .one && lake exe cache get && lake build OneSolution SixConnectivity)
bash shared/lean/publication/replay-kernel.sh .one /tmp/one-audit one OneSolution -- OneLadder.original OneLadder.count_eq OneLadder.allRows OneLadder.recP OneLadder.drec OneLadder.delta_pos Six.poly_output
python3 -I topics/ladder-one/lean/compare.py /tmp/one-audit/one/solution.ndjson
~~~

The standard-library enumeration of ordinary matchings gives the same polynomial as the scalar recurrence at all lengths from zero to sixteen. The independent rational arithmetic gives strictly positive Bernstein coefficients at all eight initial determinant checks. [Verifier](verify.py) · [Exact results](checks.txt)

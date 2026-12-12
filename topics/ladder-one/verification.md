# Cap-one matching theorem verification

The independently specified polynomial counts edge subsets of the standard two-row graph with no shared endpoints. The formal conclusion gives every zero, its multiplicity and its place between consecutive zeros in the next row. The comparison theorem proves equality with the singleton-piece enumerator by an explicit weight-preserving bijection. [Specification](lean/OneStatement.lean) · [Bijection](lean/OneMatching.lean) · [All-length proof](lean/OneSolution.lean)

The native research build used Lean 4.33.1 and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The audit of `OneLadder.original` reported `propext`, `Classical.choice` and `Quot.sound`. The publication target is Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The November 16 release of Lean 4.36.0 was the latest stable release at the time of the audit. The Ubuntu 24.04 build used Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the mathlib revision above, lean4export 3.1.0 and the bundled independent Rust kernel Nanoda at `4c544ed4099c8227f07d5de77ad1e69fb0740a27`. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

The official kernel accepted the export. Nanoda checked all 18,347 declarations with its axiom allowlist enforced. The export contained 1,583,251 expressions and had SHA-256 `394aa58de74478f08ce1fcb111f182a47fa674d6aad064697c7b1b7c1b420cfe`. The dependency audit found precisely `propext`, `Classical.choice` and `Quot.sound` for each of the seven audited declarations. The comparison script located the exported definition of `CapOneStatement.claim` and checked that the type of `OneLadder.original` is exactly that constant. [Audited build](https://github.com/ProgramComputer/open-math-research/actions/runs/48936247820) · [Machine-readable report](checks/summary.json) · [Binary hashes](checks/toolchain.txt)

A fresh blind referee independently enumerated edge subsets through nine columns and recovered the eight determinant certificates by integer interpolation. The referee approved the all-length proof and matched its formal statement to the ladder definition. [Blind report](review.md) · [Referee’s exact calculation](referee_check.py)

A second mathematical reviewer reconstructed the matching rows by vertex deletion through 21 columns, checked them by edge subsets through eight columns, and recomputed the Bernstein coefficients in a different basis. The review records its scope and the source-attribution disclosure. [Independent report](independent-review.md) · [Independent calculation](independent.py)

From the repository root on Linux run the following commands with the shared publication tools. The final script tests that the exported theorem has the exact type of the separately supplied specification.

~~~sh
bash topics/ladder-one/lean/prepare.sh
(cd .one && lake exe cache get && lake build OneSolution SixConnectivity)
bash shared/lean/publication/replay-kernel.sh .one /tmp/one-audit one OneSolution -- OneLadder.original OneLadder.count_eq OneLadder.allRows OneLadder.recP OneLadder.drec OneLadder.delta_pos Six.poly_output
python3 -I topics/ladder-one/lean/compare.py /tmp/one-audit/one/solution.ndjson
~~~

The standard-library enumeration of ordinary matchings gives the same polynomial as the scalar recurrence at all lengths from zero to sixteen. The independent rational arithmetic gives strictly positive Bernstein coefficients at all eight initial determinant checks. [Verifier](verify.py) · [Exact results](checks.txt)

Proof sources are archived on Zenodo from verified publication commit `ae65095889622b164990a8a46be25fd49ba8427b`. The ZIP has SHA-256 `60a2d4a8332c1e5bf14f81831461f92773440e70621fddf1efdae7447f5891bc`. [Version-specific DOI 10.5281/zenodo.25113317](https://doi.org/10.5281/zenodo.25113317)

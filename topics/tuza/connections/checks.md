# Reproducing the finite checks

Return to the [research map](README.md) for the mathematical statements, review status and unresolved questions. This record covers computations in the nine folders here. The [pseudoforest theorem](../pseudoforest/README.md) has a separate proof with no computational assumption.

## Requirements and commands

Use Python 3.10 or later with assertions enabled. No third-party modules are needed. The C++ checks require a C++17 compiler available as `c++`, with GCC or Clang bit-count intrinsics and signed 128-bit integers. Allow about 4 GiB of memory for the largest Python calculation. The checks run one at a time. The [runner](replay.py) compiles into a temporary directory and removes it on exit.

From this folder run

```sh
python3 -B replay.py
```

Expect `PASS for self-contained checks. Optional graph6 scans skipped.` This includes the fixed nine-vertex witness. To repeat both exploratory scans as well, use curl to obtain [Brendan McKay’s graph6 file](https://users.cecs.anu.edu.au/~bdm/data/graph9.g6) and pass its path to the runner.

```sh
data=$(mktemp)
curl -fsSL https://users.cecs.anu.edu.au/~bdm/data/graph9.g6 -o "$data"
python3 -B replay.py --graph9 "$data"
rm "$data"
```

Expect `PASS for self-contained checks and both graph6 scans.` The runner checks the file digest given in the [scan description](polyhedral/README.md#exploratory-scan). Lines beginning with `fail` exhibit failures of the stronger packing-loss test. In each final `failures=a,b` pair, the first count measures cover-test failures and the second measures packing-loss failures. The graph6 file is unnecessary for every other check.

## What the checks establish

These computations were replayed on 24 December 2026 with Python 3.13.5 and Apple Clang 21.0.0. A finite run does not supply a Lean or Rocq proof. In particular the two topological inputs on ordinary graphs and rainbow faces, the probabilistic tree recursions, and the reductions from the original graph remain mathematical arguments.

| Track | Reproducible check | Scope |
| --- | --- | --- |
| [Topology](topology/README.md) | [Python](topology/verify.py) and [independent C++](topology/local.cpp) agree on 2,650,284 shared sets handled with one reserved edge and 474,266 with two. The [subgraph enumeration](topology/proper.py) checks 6,527 candidates. | Exhaustive for the stated local lemma with nine shared colors. Smaller sets follow by monotonicity. |
| [Coding and designs](coding/README.md) | [Local and global checks](coding/check.py) include every matching size on six vertices. The [nonmatching check](coding/nonmatching.py) finds 8,577 and 986,785 eligible labelled pairs at orders five and six. | Finite tests of the block rules and the inequality. The proof treats unbounded orders. |
| [Duality](duality/README.md) | [Eight deletions](duality/check.py) in the five-line system give the matching and cover profile. | The example realizes local numerical conditions in a triple system. Its realization by graph triangles is not established. |
| [Probability](probability/README.md) | [Rational intervals](probability/verify.py) and [direct integration bounds](probability/rectangles.py) check the matching estimates. The [cover checker](probability/cover.cpp) uses 21,031 boxes. The [independent checker](probability/indep.cpp) uses 8,148 rectangles. [Exact constants](probability/recalc.py) cover both cover tests. | Enclosures over continuous parameter ranges, with the validity of the reductions justified in the notes and reviews. |
| [Integer polyhedra](polyhedral/README.md) | [The fixed witness](polyhedral/obstruction.py) has optima 6 and 7 before restoration, 6 and 8 afterward. The [terminal scan](polyhedral/test.cpp) and [witness search](polyhedral/find.cpp) read 274,668 inputs each. | The witness rules out a weakened criterion. The scans do not establish a general coupling lemma. |
| [Statistical mechanics](statistical/README.md) | [Polynomial scan](statistical/derivatives.py) checks every labelled graph through seven vertices and a failed per-edge charge on a book. | Evidence for the derivative question and an exact obstruction to that charge. |
| [Algebra](algebra/README.md) | [Star and cycle checks](algebra/check.py) include 32,768 labelled graphs of order six, abstract contact patterns through length 15 and a nested pair example. | The finite star test drops the cover-dependent saving. The nested contacts leave cover slack. |
| [Spectral theory](spectral/README.md) | [Rational bounds and frames](spectral/verify.py) check both integral estimates, five lifts and 729 support systems. | The packing and cut bounds require the stated representation and degree assumptions. |
| [Geometry](geometry/README.md) | [Path-power bounds](geometry/check.py) check 5,859 finite pairs and 62 affine tails. | Exact small-radius arithmetic. The Skolem construction and large-radius argument are separate. |

The two scripts [nonmatching.py](coding/nonmatching.py) and [rectangles.py](probability/rectangles.py) were written during editing to reproduce calculations described by the blind reviewers. The reviewers’ original judgments concern the drafts identified in their reports. Follow-up notes record the clarifications made after review.

## Simultaneous boundary profiles

Follow the [separate reproduction instructions](duality/losses/README.md#reproduce-the-exact-checks). The workflow runs the exact Python elimination, the matching enumeration and both independent C++ checks. The optional HiGHS comparison in the review is numerical.

## Maximum packings and paths

The [two exhaustive checks](packing-units/README.md#reproduce-the-finite-checks) enumerate maximum packings on all labeled six- and seven-vertex graphs. The second also checks the difference between a prescribed choice of paths and the existence of a compatible choice.

# Pinned antecedent reductions

The main package reproduces the new incidence closure, the independent-common
subtheorem, and the four-center certificates locally. It uses the previously
reviewed reductions listed below. Their complete proofs, checkers and independent
reports are retained at one immutable public research commit. Replaying the
new package does not independently rerun those antecedent computations.

All statements concern finite simple graphs with maximum degree at most eleven
and at most four triangles on every edge. In an edge-minimal counterexample,
there are no edges of codegree zero or one. The dense reductions first exclude
four or more edges in a four-common-neighbor graph. The five-clique reduction
then excludes a triangle in that graph. The path, star and path-plus-isolate
reductions exclude the remaining triangle-free nonmatchings. The resulting
four-common-neighbor graph is a matching, possibly empty. These implications
are the structural premise for the incidence layer.

| Antecedent | Complete argument | Independent review |
|---|---|---|
| Dense common neighborhoods | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/diamond-neighborhood.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/review/diamond-independent-review.md) |
| Four-cycle | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/four-cycle/README.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/four-cycle/review/README.md) |
| Paw | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/paw/proof.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/review/paw-peer-review.md) |
| Five-clique | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/five-clique/README.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/five-clique/review/README.md) |
| Four-vertex path | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/path-four/proof.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/path-four/review/README.md) |
| Three-leaf star | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/star/README.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/review/star-peer-review.md) |
| Three-vertex path plus isolated vertex | [Proof](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/path-isolate/README.md) | [Review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/path-isolate/review-pruning/README.md) |

The path-plus-isolate step also has a separate [three-center certificate
review](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/path-isolate/review-triple/README.md).
The pinned [source and eligibility record](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/eligibility.md) and
[historical computation record](https://github.com/ProgramComputer/open-math-research/blob/9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b/topics/tuza/verification.json) preserve provenance.
They are not copied as the main package's current landing or verification record.

The antecedent commit is `9fc4bef7178bd0aaa6fb0a47c76e34d89ff78a1b`. All of these reviews are
agent-assisted and nonblind. **Formal verification: none.**

# Convexity of the unimodality region for two Bernoulli variables

🟩 **Full · Lean 4.37.1** for [Schlemm’s Problem 1, p. 3](https://arxiv.org/pdf/1405.4496v1#page=3), with the symmetry and antidiagonal conventions of Section 3.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25740178.svg)](https://doi.org/10.5281/zenodo.25740178)

[Theorem 1 and proof (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

For two independent Bernoulli variables, divide the log Laplace transform of their centered sum by the square of the tilt. The region of parameters satisfying Schlemm’s unimodality test is convex. The proof varies the tilt along a curve that gives a concave upper bound on the difference of the two probabilities.

Lean verifies the chord property from the derivative test and proves $3(p-q)^2<1$ along every nonconstant open chord. The manuscript also proves strict convexity of the closure. The sharp Laplace bound in Problem 2 is a different question.

## Reproduce

Start at the repository root. With Tectonic, Python 3 and the TeX bundle available, run

~~~sh
python3 -B shared/manuscripts/check.py --build --links topics/bernoulli-region/paper.tex
~~~

Expect a clean build and successful citation checks. For Lean and the independent kernels use the [pinned build instructions](verification.md#clean-build-and-kernel-replay).

The [dated statement](https://arxiv.org/pdf/1405.4496v1#page=3) supplies the numbering. See the [journal citation](https://doi.org/10.1007/s10959-014-0564-x) and [issue #887](https://github.com/ProgramComputer/open-math-research/issues/887) for provenance and the prior-work search. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

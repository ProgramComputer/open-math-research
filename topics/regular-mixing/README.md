# Optimal regular schedules for two contracting Markov rules

**🟩 Full · Lean 4.37.1** verifies the deterministic schedule theorem, including the zero-phase formula, strict regularity of every block, convergence and optimality for the limit inferior.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25798331.svg)](https://doi.org/10.5281/zenodo.25798331)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean statement](lean/AverageClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

## Result

A controller chooses between two fixed rules without observing the realized state. Each rule has a two-state stochastic matrix $P_j$ and a real reward vector. Assume $|P_j(1,1)-P_j(2,1)|<1$ for each rule. Both slopes may have either sign. There exists a frequency $\theta\in[0,1]$ for which the following schedule maximizes limiting expected average reward from **every initial distribution**. At time $n$ choose rule one if

$$
\lfloor(n+1)\theta\rfloor-\lfloor n\theta\rfloor=1
$$

and rule two otherwise. Every block of length $m$ has a count of rule one within strictly less than one of $m\theta$. The [checked bounds](verification.md) are uniform over all competing sequences and initial laws.

[Theorem 1(1), p. 2](paper.pdf#page=2) answers the regularity question in [#994](https://github.com/ProgramComputer/open-math-research/issues/994). Van der Laan’s [Theorem 23](https://papers.tinbergen.nl/10036.pdf#page=25) and [Corollary 15](https://papers.tinbergen.nl/10036.pdf#page=20) already give a common optimal word. [Theorem 25](https://papers.tinbergen.nl/10036.pdf#page=28) gives a pure or constant-gap optimum when either slope vanishes. His [Theorem 38, pp. 37–39](https://papers.tinbergen.nl/10036.pdf#page=39) gives regularity under additional conditions. The question here, motivated by [§7.1](https://papers.tinbergen.nl/10036.pdf#page=42), removes the threshold, sign and composition assumptions. See the [literature comparison](literature.md).

[Sections 2–5](paper.pdf#page=3) give the complete written argument. When some slope is nonpositive, a pure action or a periodic schedule suffices. For positive slopes, balancing the gaps between uses of a rule optimizes a family of convex costs. The result does not require the optimal frequency to be rational.

**Separate written result.** [Theorem 1(2)](paper.pdf#page=2) constructs an optimal stationary threshold for the process whose state is the probability distribution. Its proof and the expectation argument for randomized competitors are outside the Lean claim. The model excludes a selector observing the underlying realized state. No performance improvement in field operation is claimed.

## Reproduce

1. For the formal proof use the [Linux prerequisites and exact kernel replay commands](verification.md#clean-build-and-kernel-replay). Expect acceptance of `AverageControl.resolution : AverageControl.Claim`.
2. With Python 3.10 or later and assertions enabled, run `python3 test_cycles.py` in this folder. Expect 42,480 normalization checks and 401,310 cycles, followed by threshold checks.
3. Run `python3 independent.py` here. Expect the original-coordinate examples to pass, 6,156 gap identities, 90 crossing intervals and 1,122 admissible block paths. These finite tests supplement the proof.
4. With Tectonic 0.17.0, Python and curl, run `python3 shared/manuscripts/check.py --build --links topics/regular-mixing/paper.tex` from the repository root. Expect successful citation checks and a matching PDF.

ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review. See the [independent specification](comparison.md) and [review records](blind-review.md).

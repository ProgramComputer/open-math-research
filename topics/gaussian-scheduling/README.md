# Sending the larger Gaussian reading can be suboptimal

**Disproof.** [Vasconcelos and Mitra, Remark 3, p. 235](https://mullervasconcelos.github.io/Resources/ODSS.pdf#page=4) conjectured that sending the larger absolute reading with their decoder minimizes expected squared error. Two independent standard normal readings give a counterexample. Each policy in the original pair remains a best response to the other.

**Formal verification** 🟩 Full · Lean 4.37.1 for the strict Gaussian counterexample. [Statement](lean/GaussianClaim.lean) · [Proof](lean/GaussianResolution.lean) · [Rebuild and replay](verification.md#clean-build-and-kernel-replay)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25736322.svg)](https://doi.org/10.5281/zenodo.25736322)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Short proof](proof.md) · [Blind review](blind-review.md) · [Sources](literature.md) · [Issue 839](https://github.com/ProgramComputer/open-math-research/issues/839)

## How one packet reveals the missing sign

The scheduler sees both readings. The receiver gets one index and the corresponding unmodified reading. Keep the original policies whenever either magnitude exceeds $1/4$. Otherwise, send the first value if the signs agree and the second if they differ. The transmitted magnitude tells the receiver which rule was used. Inside the square the index tells it how to recover the other sign. The receiver then estimates the missing magnitude by $1/8$.

[Theorem 2](paper.pdf#page=2) proves a strict improvement for the exact distribution. The independent example is enough to disprove global optimality. [Vasconcelos and Zhang](https://arxiv.org/pdf/2405.10892v1#page=6) had reported an empirical improvement in 2024. [Boda and Narayan](square-screen.md) used the same index choice for two bits.

## Further results on paper

- [Theorem 4](paper.pdf#page=3) covers every joint density continuous and positive at the origin. It improves on max scheduling paired with any finite-risk estimator, including the proposed soft estimator for correlated readings.
- [Theorem 5](paper.pdf#page=3) characterizes both optimal schedulers for uniform readings on a square. The sign rule also maximizes success probability at each error tolerance.
- [Proposition 6](paper.pdf#page=5) changes the cutoff to $5/3$ and the estimate to $2/3$. The expected sum of squared errors is below $0.3022$, compared with $1-2/\pi$ for the benchmark. The globally optimal Gaussian policy remains unknown.

## Reproduction

At the repository root, use Python 3.10 or later with assertions enabled. The manuscript check also requires Git, Tectonic, curl and network access.

~~~sh
python3 -B topics/gaussian-scheduling/review/compare.py
python3 -B shared/manuscripts/check.py --build --links topics/gaussian-scheduling/paper.tex
~~~

Expect two PASS lines from the exact rational check, then six confirmed links and a matching PDF. Follow the [Lean instructions](verification.md) separately.

ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

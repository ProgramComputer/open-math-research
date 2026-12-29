# A period-nine optimum for open-loop machine maintenance

🟩 **Full · Lean 4.37.1** for optimality of the proposed cycle in the two-state transition-matrix model and the finite reward bounds of Theorem 1.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25748526.svg)](https://doi.org/10.5281/zenodo.25748526)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Written proof](proof.md) · [Lean statement](lean/OpenClaim.lean) · [Theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Working earns one unit when the machine is good and can then cause failure with probability $1/5$. Repair earns nothing and restores a failed machine with probability $3/10$. The operator sees neither the machine state nor the realized rewards when choosing actions.

**[Theorem 1](paper.pdf#page=1).** Repeating **WWRWRWRWR**, where W means work and R means repair, maximizes the long-run expected average reward from every initial distribution. The optimum is $1854185/5398383$. The upper bound covers aperiodic schedules as well.

Dinard van der Laan states the cycle conjecture in the [2011 journal abstract, p. 307](https://doi.org/10.1017/S0269964811000039). The [author's discussion paper, Example 7, equation (6)](https://papers.tinbergen.nl/10036.pdf#page=13) specifies the model. [Example 39](https://papers.tinbergen.nl/10036.pdf#page=41) explains the threshold hypothesis used for the conditional result.

The [paper also characterizes optimal schedules](paper.pdf#page=4) by how often they depart from the periodic pattern and proves [local stability](paper.pdf#page=5) under changes in the failure and repair probabilities. Both extensions are outside Lean.

## Reproduce

Use Python 3.9 or later with assertions enabled. Run both scripts in this directory.

1. Run `python3 check.py`. Expect nine identities, thirteen strict bounds and minimum gap $24299/53983830$.
2. Run `python3 reproduce.py`. Expect the same gain and gap, and agreement on all eleven lines. This independent calculation starts from the two-state phase equations.
3. Follow the [clean build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Machine.resolution : Machine.Claim`.
4. With Python and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/period-nine/paper.tex` from the repository root. Expect a matching PDF and successful link checks.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #979](https://github.com/ProgramComputer/open-math-research/issues/979).

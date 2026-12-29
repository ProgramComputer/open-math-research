# Three widths defeat the conjectured ECT limit

🟩 **Full · Lean 4.37.1** for the disproof, including arbitrary tie choices and a processor-dependent additive constant.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25743395.svg)](https://doi.org/10.5281/zenodo.25743395)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

For parallel jobs with a unit overhead per additional processor, the Earliest Completion Time rule minimizes the finish time of each job in order. [Havill, Mao and Dimitrov, §3, p. 395 and §6](https://www.cs.wm.edu/~wxmaox/C19.pdf#page=3) and [Dutton and Mao, abstract, p. 136](https://actapress.com/Abstract.aspx?paperId=31967) proposed $30/13$ as its limiting competitive ratio. See the [precise model in §2](https://www.cs.wm.edu/~wxmaox/C27.pdf#page=2).

With $25n$ processors, repeat the three sizes $(21n)^2,(17n)^2,(25n)^2$. The [first theorem](paper.pdf#page=1) gives a ratio of at least $(3150n-75)/(1355n)$. Its limit is $630/271>30/13$. This is a lower bound on the limit superior of the worst-case ratio. The actual limit is unknown from this example.

## Reproduce

1. With Python 3.10 or later, run `python3 check.py` in this directory. Expect the independent arithmetic test to pass at 18 scales.
2. Follow the [Linux build and replay instructions](verification.md#clean-build-and-kernel-replay). Expect acceptance of `ECT.resolution : ECT.Claim`.
3. From the repository root with Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/ect-overhead/paper.tex`. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, exposition, formalization and independent agent-assisted review. [Tracking issue #925](https://github.com/ProgramComputer/open-math-research/issues/925).

# When a flexible server should postpone its exclusive job

🟩 **Full · Lean 4.37.1** for the discounted priority counterexample in the authors’ uniformized model.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25742686.svg)](https://doi.org/10.5281/zenodo.25742686)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

[Saghafian and Veatch, §IV, p. 1050](https://scholar.harvard.edu/files/saghafian/files/saghafian-veatch-ieee2016.pdf#page=5) ask whether a server should always prioritize its exclusive class when that class has the highest holding cost times service rate on the server. See also the [version of record](https://doi.org/10.1109/TAC.2015.2454771). Access to the author copy varies by network.

Consider three classes $A,B,C$ with one job each. The holding costs are $(1,1,3)$. The first two servers can serve their exclusive jobs at rates 4 and 6, respectively, or serve $C$ at rate 1. The third server serves only $C$ at rate $1/10$. Arrivals have rate $1/10000$ per class, with unit continuous discount.

The priority indices on the first server are $4>3$. Nevertheless a policy starting that server on $C$ beats every stationary policy starting it on $A$ by at least $2433419/14000000$ in the discrete cost units of [Theorem 1](paper.pdf#page=2). This disproves the general discounted conjecture. The specific floater example and average-cost priority are separate questions.

## Reproduce

1. In this directory, run `python3 verify.py` with Python 3.10 or later. Compare with the [reference output](verified.txt). Run `python3 independent.py` for a separate calculation in the authors’ class order.
2. Follow the [Linux build and kernel replay](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Dedicated.resolution : Dedicated.Claim`.
3. From the repository root, with Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/dedicated-priority/paper.tex`. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #913](https://github.com/ProgramComputer/open-math-research/issues/913).

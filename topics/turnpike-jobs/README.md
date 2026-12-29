# When to start fresh jobs on parallel machines

🟩 **Full · Lean 4.37.1** for the first conjecture of Borst, Bruno, Coffman and Phillips in [§4, printed p. 11 of the author manuscript](https://www.ee.columbia.edu/~egc/webpapers/Two-Atom.pdf#page=12) of their [1997 paper](https://doi.org/10.1017/S0269964800004708).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25738792.svg)](https://doi.org/10.5281/zenodo.25738792)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

**Theorem 1, uniform cutoff.** Jobs last one slot with probability $p$ and $k+1$ slots otherwise, independently. With $m>2$ identical machines and preemption at integer times, one policy minimizes expected makespan from every state and starts $m$ fresh jobs whenever at least $k(m-1)+1$ remain unstarted.

A fresh start reveals a job's length. To see when that information is worth getting now, count how many tests can run beside a known job. Each slot that serves it can fit at most $m-1$ tests. With enough tests left, we can defer one known unit and recover it later.

The [Lean specification](lean/TurnpikeClaim.lean) covers every $k\ge 1$ and $p\in[0,1]$, including the work horizon. The stronger state-dependent rule, the all-state result at $k=1$, sharpness and the finite decision table are proved on paper. The question for lengths $a,b$ with $1<a<b$ is separate.

## Reproduce

Use Python 3.10 or later with assertions enabled from the repository root. Expect 36,080 states and 42,705 exchange comparisons. The second command requires Tectonic with its TeX bundle.

~~~sh
python3 topics/turnpike-jobs/verify.py
python3 -B shared/manuscripts/check.py --build --links topics/turnpike-jobs/paper.tex
~~~

Follow the [Lean build and kernel replay](verification.md#clean-build-and-kernel-replay) for the formal check. [Issue #872](https://github.com/ProgramComputer/open-math-research/issues/872) records the search and its limitations. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

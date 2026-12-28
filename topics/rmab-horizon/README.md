# Fixed action sequences cannot certify a uniform restless bandit horizon

**Disproof.** [Narasimha and Gast, §4.1, Conjecture 1](https://arxiv.org/pdf/2511.08097v2#page=14), 1 September 2026, asks for a uniform choice of the horizon in [Theorem 5, (15)](https://arxiv.org/pdf/2511.08097v2#page=13). The same counterexample contradicts [Theorem 9, (21)](https://arxiv.org/pdf/2511.08097v2#page=18) for the repeated segmented policy.

**Formal verification** 🟩 Full · Lean 4.37.1. [Statement](lean/BClaim.lean), [proof](lean/BResolution.lean) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25733458.svg)](https://doi.org/10.5281/zenodo.25733458)

[Paper and proof (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Review](blind-review.md) · [Literature](literature.md) · [Issue #824](https://github.com/ProgramComputer/open-math-research/issues/824)

## Why the horizon cannot work

Each of $N$ identical three-state arms draws a fair label when it stays healthy. Half the labels request activation in expectation. All healthy arms can request activation together, but the scheduler can activate only $N/2$. The loss from that event persists because recovery is even rarer.

The stationary relaxation earns one per arm. Its zero multiplier is optimal. Every arm has a strictly positive passive two-step kernel and exactly $\rho_2=1/2$ under [Assumption 1](https://arxiv.org/pdf/2511.08097v2#page=12). At tolerance $1/8$, for every proposed fixed horizon, there is an even population for which both lower bounds exceed $5/8$. Every feasible schedule of randomized state feedback has long-run reward at most $9/16$ from every starting state. The proof includes a finite-time bound independent of the existence of a limit.

The transition law varies with $N$. This leaves open the comparison with the best hard-budget policy in (17) and allows an instance-dependent horizon. The paper also shows that the best feasible gain tends to $1/2$ and gives a variant with distinct rewards. Those refinements are outside the Lean claim.

## Reproduce the checks

Use Python 3.10 or later and a repository checkout. From the repository root, run the [independent rational check](review/reconstruction.md).

~~~sh
python3 -B topics/rmab-horizon/review/reproduce.py
~~~

Expect 829,092 positive transitions across populations of two, four and six arms. The finite test complements the proof for arbitrary horizons.

To rebuild the PDF, install Python 3, Tectonic and Poppler. Use a network connection for the citation checks. From the repository root, run

~~~sh
python3 -B shared/manuscripts/check.py --build --links topics/rmab-horizon/paper.tex
~~~

The checker compares a clean build with the published PDF and checks the review record. See [verification](verification.md) for the independent proof replays.

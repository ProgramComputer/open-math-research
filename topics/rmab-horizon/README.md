# Fixed action sequences cannot certify a uniform restless bandit horizon

**Disproof with identical arms at each population size.** [Narasimha and Gast, §4.1, Conjecture 1](https://arxiv.org/pdf/2511.08097v2#page=14), 1 September 2026, asks for a uniform choice of the horizon in [Theorem 5, (15)](https://arxiv.org/pdf/2511.08097v2#page=13). Our example also contradicts [Theorem 9, (21)](https://arxiv.org/pdf/2511.08097v2#page=18) for the repeated segmented policy.

**Formal verification** 🟩 Full · Lean 4.37.1. [Statement](lean/BClaim.lean), [proof](lean/BResolution.lean) and [build instructions](verification.md#clean-build-and-kernel-replay).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25733458.svg)](https://doi.org/10.5281/zenodo.25733458)

[Paper and proof (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Blind review](blind-review.md) · [Manuscript review](review/readability.md) · [Literature](literature.md) · [Issue #824](https://github.com/ProgramComputer/open-math-research/issues/824)

## Earlier disproof

[EDGE-Public, 25 November 2026](https://github.com/LUOLINGc325/EDGE-Public/blob/e0d6e46dfac3c180f3fc95bdf736907bf8f8a02f/papers/heterogeneous-rmab-uniform-horizon/paper.en.md), overview §5 and Part III, Theorems 4.1 and 6.2, already disproved Conjecture 1. For a fixed sequence of heterogeneous arms with strictly positive transition probabilities, the gap between the stationary relaxation and the best feasible policy tends to $1/8$ along populations divisible by four. Our [independent review](review/external-review.md) also derives the failure of (21) from their bound for every policy.

Our example uses identical arms within each population, a half budget and zero prices. Lean checks this example. The [attribution correction of 29 December 2026](literature.md#earlier-disproof) leaves the proof archive unchanged.

## Why the horizon cannot work

Each of $N$ identical three-state arms draws a fair label when it stays healthy. Half the labels request activation in expectation. All healthy arms can request activation together, but the scheduler can activate only $N/2$. The loss from that event persists because recovery is even rarer.

The stationary relaxation earns one per arm. Its zero multiplier is optimal. Each arm has a strictly positive passive two-step kernel. Its overlap in [equation (14)](https://arxiv.org/pdf/2511.08097v2#page=12) is exactly $\rho_2=1/2$, so [Assumption 1](https://arxiv.org/pdf/2511.08097v2#page=13) holds. At tolerance $1/8$, for every proposed fixed horizon, there is an even population for which both lower bounds exceed $5/8$. For every feasible schedule of randomized state feedback and every starting state, the upper limit of expected time-averaged reward per arm is at most $9/16$. The proof includes a finite-time bound independent of the existence of a limit.

The transition law varies with $N$. This argument allows an instance-dependent horizon and does not establish a gap to the best hard-budget policy in (17). For the original reward table, Corollary 6 shows that the best feasible gain tends to $1/2$. A separate variant gives all arms distinct rewards. Those refinements are outside the Lean claim.

## Reproduce the checks

Use Python 3.10 or later and a repository checkout. From the repository root, run the [independent rational check](review/reconstruction.md).

~~~sh
python3 -B topics/rmab-horizon/review/reproduce.py
~~~

Expect 829,092 positive transitions across populations of two, four and six arms. The finite test complements the proof for arbitrary horizons.

To rebuild the PDF, install Python 3.10 or later, Tectonic 0.17.0 and curl. Use a network connection for the citation checks. From the repository root, run

~~~sh
python3 -B shared/manuscripts/check.py --build --links topics/rmab-horizon/paper.tex
~~~

The checker compares a clean build with the published PDF and checks the review record. See [verification](verification.md) for the independent proof replays.

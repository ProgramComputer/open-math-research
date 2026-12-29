# Sharp price of anarchy of dominant strategies for quadratic congestion

🟩 **Full · Lean 4.37.1** for the exact worst-case ratio under weak dominance in the quadratic case of [Christodoulou and Gairing, §5, p. 10:13, immediately before (15)](https://dl.acm.org/doi/epdf/10.1145/2841229#page=13).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25739093.svg)](https://doi.org/10.5281/zenodo.25739093)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

**Theorem 1, quadratic price.** Players have unit weight and choose from individual families of subsets of a finite resource set. Each latency is a polynomial of degree at most two with nonnegative coefficients. Every profile of weakly dominant actions costs at most $13972870/6233467$ times the social optimum. A 326-player game with positive optimum attains this bound.

The two tests in the [journal paper](https://doi.org/10.1145/2841229) put all opponents at one profile or the other. A seven-player example passes both tests but fails when each opponent tosses a fair coin. Adding the fair-coin test gives the sharp bound.

The [formal statement](lean/CongestionClaim.lean) covers the universal inequality and attainment. The minimum number of players, the strict-dominance supremum, nonattainment under strict dominance and the seven-player example are proved on paper. Higher degrees are separate.

## Reproduce

Use Python 3.9 or later with assertions enabled from the repository root. The first two checks report the two profile costs and indifference for all opponent counts from 0 to 325. The third independently reconstructs the weights, load inequalities and games. The last command requires Tectonic and its TeX bundle.

~~~sh
python3 -B topics/quadratic-dominance/short.py
python3 -B topics/quadratic-dominance/check.py
python3 -B topics/quadratic-dominance/independent.py
python3 -B shared/manuscripts/check.py --build --links topics/quadratic-dominance/paper.tex
~~~

See the [Lean build and kernel replay](verification.md#clean-build-and-kernel-replay) and [issue #877](https://github.com/ProgramComputer/open-math-research/issues/877) for the verification and literature search. ProgramComputer used OpenAI Codex for research, formalization, writing and agent-assisted review.

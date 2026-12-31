# Online load maximization with immediate commitment at unit slack

**🟩 Full · Lean 4.37.1** checks the quantitative lower bound and the disproof of the conjectured optimal ratio at unit slack.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25838769.svg)](https://doi.org/10.5281/zenodo.25838769)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Formal statement](lean/AdmissionClaim.lean) · [Lean proof](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

## Result

A job of duration $p>0$ arrives at time $r$ with deadline $d\ge r+2p$. The scheduler must reject it or immediately fix a start time and one of $m$ identical machines. Jobs run without interruption. The goal is to maximize the total duration of accepted jobs.

Jamalabadi, C. Schwiegelshohn and U. Schwiegelshohn [conjectured in §1.1, p. 340](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=2) that their deterministic lower bound was optimal for every machine count and slack parameter. At unit slack their [formula on p. 342](https://tildeweb.au.dk/~au672776/JSSspaa2020.pdf#page=4) gives $2+1/m$.

**[Theorem 1](paper.pdf#page=1).** For every $m\ge576$, deterministic scheduler, real $0\le\rho<1151/575$ and fixed real $B$, some finite input $I$ with strictly increasing release times satisfies

$$
\mathrm{OPT}(I)>\rho\cdot \mathrm{ON}(I)+B.
$$

Here $\mathrm{OPT}$ is the maximum offline load and $\mathrm{ON}$ the scheduler's load. Since $1151/575=2+1/575>2+1/m$, this disproves universal optimality. The worst-case ratio stays bounded away from two even as the number of machines grows. The exact optimum remains open in this range. The proof makes no prediction about utilization on particular workloads.

## Why six inputs suffice

The adversary offers the same initial jobs on every input. Each accepted initial job occupies a machine just before exactly one of seven times. A [test targeting one of these times](paper.pdf#page=2) forces all the jobs accepted in that test to share a short interval with the initial reservations counted there. This common interval can move earlier as jobs arrive. Offline, two jobs fit on each machine because the scheduler can order them by the midpoints of their time windows.

The [six continuations](paper.pdf#page=3) leave different free intervals for the initial jobs. Their weights charge every possible initial reservation equally. The [weighted sum](paper.pdf#page=4) shows that at least one continuation defeats the proposed guarantee. The construction uses the actual commitments, so it gives no conclusion here about randomized policies against an oblivious adversary.

See the [source comparison](comparison.md), [literature search](literature.md) and [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/1002). The original paper appeared in [SPAA 2020](https://doi.org/10.1145/3350755.3400271). This result concerns the optimality conjecture. It preserves the original lower bound and does not assess the separate upper bound for Algorithm 1.

## Reproduce the checks

From the repository root, use Python 3.10 or later with assertions enabled and Tectonic 0.17.0 with its standard bundle. Link checking requires curl and network access.

~~~sh
python3 topics/commitment-slack/check.py
python3 -B shared/manuscripts/check.py --build --links topics/commitment-slack/paper.tex
~~~

The [independent arithmetic check](check.py) reports six continuations, seven equal costs, ratio $1151/575$ and loss below $1578m$. The manuscript check compares a clean build with the published PDF. Both print `PASS`. For the complete proof, follow the [Lean build and three kernel checks](verification.md#clean-build-and-kernel-replay).

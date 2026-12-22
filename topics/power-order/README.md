# Local–global precedence for single-machine scheduling with power costs

**Theorem.** Minimize $\sum_k w_k C_k^\beta$ on one machine, with positive processing times, nonnegative weights and any real $\beta\gt0$. Two jobs $i,j$ have the following equivalent properties.

1. Placed consecutively at any start time $t\ge0$, the order $ij$ costs strictly less than $ji$.
2. Every optimal schedule puts $i$ before $j$, whatever other jobs are present.

This proves [Bansal, Dürr, Thang and Vásquez, Conjecture 1](https://arxiv.org/pdf/1304.6188v5#page=4), using [equation (2)](https://arxiv.org/pdf/1304.6188v5#page=8) for strictness. [Journal of Scheduling 20 (2017), 239–254](https://doi.org/10.1007/s10951-015-0466-5).

**Formal verification** · 🟩 Full · Lean 4.37.1. [Original definitions](lean/PowerQuestion.lean) · [Theorem](lean/PowerResolution.lean) · [Build, statement comparison and kernel replays](verification.md)

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25447854.svg)](https://doi.org/10.5281/zenodo.25447854)

The missing case was $0\lt\beta\lt1$ with the longer job preferred. In that case a comparison at the actual start of a reversed block $jBi$ already certifies a cheaper permutation of that block. The proof averages the costs of $Bij$ and $iBj$ with a weight that controls every intervening job simultaneously.

Exact search can use this rule to discard orders. In a [synthetic square-root benchmark](measurement.md), subset search visited 11,466 states with the new rule and 23,901 with the earlier rules, over 75 instances of 20 jobs. Unrestricted dynamic programming verified every optimum. These are state counts. Computational complexity and operational energy savings remain separate questions.

- [Proof](proof.md) and [manuscript](paper.tex)
- [Sources, tie conventions and priority search](literature.md) and [tracking issue](https://github.com/ProgramComputer/open-math-research/issues/580)
- [Independent reconstruction](independent.md) and [fresh blind review](blind.md), both agent-assisted

ProgramComputer with OpenAI Codex assistance.

## Check the published manuscript

[Manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Use Python 3.10 or later and Tectonic 0.17.0. Run this command from the repository root.

~~~sh
python3 -B shared/manuscripts/check.py --build topics/power-order/paper.tex
~~~

Expect `PASS` for each source. The checker compares the clean build with the published PDF. See the [independent manuscript review and editorial response](manuscript-review.md).

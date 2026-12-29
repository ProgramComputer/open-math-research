# A strict gap for online completion time with extra machines

🟩 **Full · Lean 4.37.1** for the negative answer to the fixed-machine question of [Epstein and van Stee, §§4.2 and 5, p. 17](https://math.haifa.ac.il/lea/flow.pdf#page=17).

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25742027.svg)](https://doi.org/10.5281/zenodo.25742027)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

Jobs arrive over time and reveal their processing times on arrival. A machine cannot interrupt a job once it starts. No fixed number $m\ge1$ of online machines suffices to match the total completion time of one offline machine on all inputs.

Set $N_{-1}=1$, $N_i=256N_{i-1}^5$ for $0\le i\le m$, and $n=2N_m$. For every randomized online policy there is a fixed input of $n$ jobs with

$$
\mathbb{E}\sum_j C_j > (1+1/n)\thinspace \mathrm{OPT}_1.
$$

The policy can know $n$ and both exact extreme job lengths. The input is independent of the realized random choices. The optimal rate as $m$ grows remains open.

The authors' earlier deterministic lower bound for flow time already excludes literal pointwise domination in its model by cancelling release dates. Here the gap is quantitative and the inputs have positive lengths. The [paper](paper.pdf#page=5) also gives one distribution against all policies. The [2003 author manuscript](https://math.haifa.ac.il/lea/flow.pdf) supplies the precise question. We could not confirm its wording in the [2006 version of record](https://doi.org/10.1016/j.dam.2005.05.016).

## Reproduce

1. Follow the [clean build](verification.md#clean-build-and-kernel-replay) on Linux. Expect acceptance of `Extra.resolution : Extra.Claim`.
2. With Python 3 and Tectonic, run `python3 shared/manuscripts/check.py --build --links topics/extra-machines/paper.tex` from the repository root. Expect a clean build and matching records.

ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #904](https://github.com/ProgramComputer/open-math-research/issues/904).

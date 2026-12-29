# Greedy battery dispatch can strictly increase the optimal vehicle queue

🟩 **Full · Lean 4.37.1** for the exact optima disproving [Zhang, Chen, Han and Cao, Conjecture 1, §IV.D, p. 5](https://arxiv.org/pdf/1301.2457v1#page=5) in the dated 2013 storage model.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25737920.svg)](https://doi.org/10.5281/zenodo.25737920)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

A station can pay for service when electricity is cheap and save stored energy for a more expensive slot. Forcing it to use the battery first removes this option. Could a better choice of service times compensate?

**Theorem 1.** With two chargers, one vehicle per slot, unit storage and independent fair draws of price and replenishment, the minimum long-run mean queue at a cost cap of $7/8$ is $1$ with flexible dispatch and $9/8$ with forced greedy use. The lower bounds allow every randomized scheduling policy that uses the observed history. The paper and [specification](lean/EVClaim.lean) fix the initial state and the timing of each draw.

The [source comparison](sources.md) distinguishes a later conference abstract reporting greedy optimality. We could not verify the full text or its assumptions on storage. Our conclusion concerns the dated preprint. This model comparison gives no measured improvement at a deployed station.

## Reproduce

Use Python 3.9 or later from the repository root. The arithmetic check reports 184 actions and both policies. With Tectonic and its TeX bundle, the second command checks the clean build, PDF and references.

~~~sh
python3 topics/charging-queue/check.py
python3 -B shared/manuscripts/check.py --build --links topics/charging-queue/paper.tex
~~~

Follow the [Lean build and kernel replay](verification.md#clean-build-and-kernel-replay) for the full formal check. [Issue #855](https://github.com/ProgramComputer/open-math-research/issues/855) records the research history. ProgramComputer used OpenAI Codex for research, writing, formalization and agent-assisted review.

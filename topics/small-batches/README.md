# Greedy batch scheduling with small jobs

🟩 **Full · Lean 4.37.1** for the disproof of [Dobson and Nambimadom, QM 92-03, Appendix, p. 30](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=32). The sharp replacement factor has a separate written proof.

[![Archived Lean proof sources](https://zenodo.org/badge/DOI/10.5281/zenodo.25741144.svg)](https://doi.org/10.5281/zenodo.25741144)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof guide](proof.md) · [Lean theorem](lean/Resolution.lean) · [Verification](verification.md) · [Blind review](blind-review.md)

A single machine runs batches of jobs. Jobs in a batch must come from one family and fit together. With every job smaller than $1/k$ of capacity, the [density-first rule in §4.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=6643&itemId=4423#page=16) can exceed the conjectured worst-case factor $(k+4)/(k+1)$ for weighted completion time. In Proposition 2 the greedy cost $G$ exceeds even that factor times a feasible cost $C$.

| $k$ | Jobs | $G$ | $C$ | $(k+1)G-(k+4)C$ |
|---|---:|---:|---:|---:|
| 3 | 40 | 916344 | 523542 | 582 |
| 7 | 48 | 348156 | 252444 | 8364 |

Theorem 1 of the paper gives the exact supremum $1+2\sqrt{k-1}/k$ for every integer $k\ge2$. The excess over one therefore decays on the scale of $1/\sqrt{k}$. Both the strict and the inclusive volume cap give this supremum. The theorem allows positive family-dependent processing times.

## Reproduce

1. In this folder use Python 3.10 or later with assertions enabled. Run `python3 k3.py` and `python3 verify.py`. Expect the two rows above.
2. Run `python3 independent.py`. Expect lower bounds on the optimal costs equal to the two comparison costs.
3. Follow the [Lean instructions](verification.md#clean-build-and-kernel-replay). Expect acceptance of `Batching.resolution : Batching.Claim`.
4. With Tectonic and Python 3 run `python3 shared/manuscripts/check.py --build --links topics/small-batches/paper.tex` at the repository root. Expect a clean build and matching records.

The [1992 working paper](https://urresearch.rochester.edu/institutionalPublicationPublicView.action?institutionalItemVersionId=4423) is the source of the conjecture. We could verify only the abstract of the [2001 journal version](https://doi.org/10.1287/opre.49.1.52.11189). ProgramComputer used OpenAI Codex for research, writing, formalization and independent agent-assisted review. [Tracking issue #899](https://github.com/ProgramComputer/open-math-research/issues/899).
